"""Build deterministic, bounded ZIP assets from an audited-only proof selection."""

import argparse
from collections import defaultdict
from dataclasses import dataclass
import gzip
from hashlib import file_digest, sha256
import json
from pathlib import Path, PurePosixPath
import re
from tempfile import TemporaryDirectory
from zipfile import ZIP_STORED, ZipFile, ZipInfo

from proof_archive import ROOT, validate_proof_stream
from select_archive import SCHEMA, check_selection, fully_covered


MAX_ASSET_BYTES = 1 << 30
# Standard ZIP records. Seekable output, no extra fields and no ZIP64.
ZIP_END_BYTES = 22
ZIP_MEMBER_HEADER_BYTES = 30 + 46
ZIP_MEMBER_LIMIT = 65_535
FORBIDDEN_PATH_CHARS = re.compile(r'[<>:"|?*\\\x00-\x1f]')
SHA256 = re.compile(r"[0-9a-f]{64}")


@dataclass(frozen=True)
class Entry:
    name: str
    source: Path
    stored_bytes: int
    proof_bytes: int
    proof_sha256: str

    def zip_size(self):
        return self.stored_bytes + ZIP_MEMBER_HEADER_BYTES + 2 * len(self.name.encode("utf-8"))


def collect_entries(root, receipts):
    by_case = defaultdict(list)
    names = set()
    sources = set()
    for case, receipt in receipts:
        name = receipt["archive_path"]
        relative = PurePosixPath(name)
        if (relative.is_absolute() or relative.as_posix() != name or ".." in relative.parts
                or FORBIDDEN_PATH_CHARS.search(name) or any(part.endswith((" ", ".")) for part in relative.parts)
                or not name.endswith((".lrat", ".lrat.gz")) or len(name.encode("utf-8")) > 65_535):
            raise ValueError(f"unsafe archive path: {name!r}")
        source = root.joinpath(*relative.parts).resolve(strict=True)
        if not source.is_relative_to(root) or not source.is_file():
            raise ValueError(f"proof is not a file inside the archive root: {name}")
        if name.casefold() in names or source in sources:
            raise ValueError(f"duplicate archive path: {name}")
        names.add(name.casefold())
        sources.add(source)
        stored, raw, digest = (receipt[key] for key in ("archive_bytes", "proof_bytes", "lrat_sha256"))
        if (type(stored) is not int or stored <= 0 or source.stat().st_size != stored
                or type(raw) is not int or raw <= 0 or type(digest) is not str or not SHA256.fullmatch(digest)):
            raise ValueError(f"missing or invalid proof size or digest at {name}")
        by_case[case].append(Entry(name, source, stored, raw, digest))
    if not by_case:
        raise ValueError("no proof entries selected")
    return by_case


def plan_parts(entries, max_bytes):
    part = []
    size = ZIP_END_BYTES
    for entry in sorted(entries, key=lambda row: row.name):
        cost = entry.zip_size()
        if ZIP_END_BYTES + cost >= max_bytes:
            raise ValueError(f"{entry.name} cannot fit in an archive under {max_bytes} bytes")
        if part and (size + cost >= max_bytes or len(part) == ZIP_MEMBER_LIMIT):
            yield size, part
            part = []
            size = ZIP_END_BYTES
        part.append(entry)
        size += cost
    if part:
        yield size, part


class StoredBytes:
    """Copy and hash the exact original bytes consumed by the LRAT reader."""

    def __init__(self, original, member, expected):
        self.original = original
        self.member = member
        self.expected = expected
        self.size = 0
        self.digest = sha256()

    def read(self, size):
        block = self.original.read(size)
        self.size += len(block)
        if self.size > self.expected:
            raise ValueError("stored proof exceeds its declared size")
        self.digest.update(block)
        self.member.write(block)
        return block


def write_member(archive, entry):
    info = ZipInfo(entry.name, date_time=(1980, 1, 1, 0, 0, 0))
    info.create_system = 3
    info.external_attr = 0o100644 << 16
    info.file_size = entry.stored_bytes
    with entry.source.open("rb") as original, archive.open(info, "w") as member:
        stored = StoredBytes(original, member, entry.stored_bytes)
        if entry.name.endswith(".gz"):
            with gzip.GzipFile(mode="rb", fileobj=stored) as uncompressed:
                validate_proof_stream(uncompressed, entry.proof_bytes, entry.proof_sha256, entry.name)
        else:
            validate_proof_stream(stored, entry.proof_bytes, entry.proof_sha256, entry.name)
        if stored.size != entry.stored_bytes:
            raise ValueError(f"stored proof size changed at {entry.name}")
    return {"archive_path": entry.name, "bytes": stored.size, "sha256": stored.digest.hexdigest(),
            "lrat_bytes": entry.proof_bytes, "lrat_sha256": entry.proof_sha256}


def package(root, output, receipts, selection_digest, max_bytes):
    if not ZIP_END_BYTES < max_bytes <= MAX_ASSET_BYTES:
        raise ValueError(f"asset size limit must be at most {MAX_ASSET_BYTES} bytes")
    if output.exists() or output.is_symlink():
        raise FileExistsError(output)
    by_case = collect_entries(root, receipts)
    assets = []
    with TemporaryDirectory(dir=output.parent, prefix=".proof-assets-") as temporary:
        stage = Path(temporary) / "assets"
        stage.mkdir()
        for case, entries in sorted(by_case.items()):
            if not re.fullmatch(r"p[0-9]+-[a-z0-9-]+", case):
                raise ValueError(f"unexpected partition case name: {case!r}")
            for index, (expected, members) in enumerate(plan_parts(entries, max_bytes), 1):
                filename = f"proofs-{case}-{index:04}.zip"
                file = stage / filename
                with ZipFile(file, mode="x", compression=ZIP_STORED, allowZip64=False) as archive:
                    records = [write_member(archive, entry) for entry in members]
                if file.stat().st_size != expected:
                    raise ValueError(f"unexpected ZIP size for {filename}")
                with file.open("rb") as stream:
                    asset_digest = file_digest(stream, "sha256").hexdigest()
                assets.append({"case": case, "file": filename, "bytes": expected,
                               "sha256": asset_digest, "entries": records})
        index_name = "proof-assets.json"
        index = {"schema": 1, "selected_manifest_sha256": selection_digest, "zip_limit_bytes": max_bytes,
                 "assets": assets}
        data = (json.dumps(index, indent=2, sort_keys=True) + "\n").encode("utf-8")
        (stage / index_name).write_bytes(data)
        sums = [(item["sha256"], item["file"]) for item in assets]
        sums.append((sha256(data).hexdigest(), index_name))
        (stage / "SHA256SUMS").write_text("".join(f"{digest}  {name}\n" for digest,name in sums),
                                        encoding="ascii", newline="\n")
        if output.exists() or output.is_symlink():
            raise FileExistsError(output)
        stage.rename(output)
    return index


def main():
    if not __debug__:
        raise RuntimeError("archive selection validation requires Python assertions")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("selection", type=Path, help="manifest from select_archive.py select --audited-only")
    parser.add_argument("output", type=Path, help="new directory for ZIP assets and checksums")
    parser.add_argument("--root", default=ROOT, type=Path)
    parser.add_argument("--max-asset-bytes", default=MAX_ASSET_BYTES, type=int)
    args = parser.parse_args()
    selection = args.selection.read_bytes()
    document = json.loads(selection)
    if document.get("schema") != SCHEMA or document.get("audited_only") is not True:
        parser.error("provide an audited-only selected archive manifest")
    coverage, receipts = check_selection(document)
    if (not fully_covered(coverage) or set(document.get("audit_sources", {})) != coverage.keys()
            or any(type(receipt.get("audit_line")) is not int or receipt["audit_line"] < 2 for _,receipt in receipts)):
        parser.error("the selection must contain a complete cover with audit references")
    result = package(args.root.resolve(strict=True), args.output.absolute(), receipts,
                     sha256(selection).hexdigest(), args.max_asset_bytes)
    print(json.dumps({"assets": len(result["assets"]), "proof_entries": len(receipts),
                      "archive_bytes": sum(row["bytes"] for row in result["assets"])}))


if __name__ == "__main__":
    main()
