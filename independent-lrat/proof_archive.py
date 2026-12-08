"""Measure archived LRAT evidence and check its raw bytes with bounded memory."""

import argparse
from collections import defaultdict
from dataclasses import dataclass
import gzip
from hashlib import sha256
import json
from pathlib import Path
from time import perf_counter
from typing import BinaryIO, Iterator


CHUNK_SIZE = 1 << 20
ROOT = Path(__file__).resolve().parent


def validate_proof(
    path: Path, expected_size: int, expected_hash: str, *, copy_to: BinaryIO | None = None
) -> None:
    """Check the uncompressed LRAT. Optionally materialize it in a fresh temporary file."""
    if expected_size < 0:
        raise ValueError("negative declared proof length")
    opener = gzip.open if path.name.endswith(".gz") else Path.open
    with opener(path, "rb") as source:
        validate_proof_stream(source, expected_size, expected_hash, str(path), copy_to=copy_to)


def validate_proof_stream(
    source: BinaryIO, expected_size: int, expected_hash: str, label: str,
    *, copy_to: BinaryIO | None = None,
) -> None:
    """Check an already uncompressed LRAT stream in bounded memory."""
    if expected_size < 0:
        raise ValueError("negative declared proof length")
    digest = sha256()
    remaining = expected_size
    while True:
        block = source.read(min(CHUNK_SIZE, remaining + 1))
        if not block:
            break
        remaining -= len(block)
        if remaining < 0:
            raise ValueError(f"{label}: exceeds declared raw length")
        digest.update(block)
        if copy_to is not None:
            copy_to.write(block)
    if remaining or digest.hexdigest() != expected_hash:
        raise ValueError(f"{label}: raw length or SHA-256 mismatch")


@dataclass(frozen=True)
class Receipt:
    case: str
    raw_path: Path
    raw_size: int
    digest: str
    archived_size: int | None
    solver_seconds: float
    checker_seconds: float

    def path(self) -> Path:
        if self.archived_size is None:
            return self.raw_path
        return self.raw_path.with_suffix(".lrat.gz")

    def stored_size(self) -> int:
        size = self.path().stat().st_size
        expected = self.raw_size if self.archived_size is None else self.archived_size
        if size != expected:
            raise ValueError(f"{self.path()}: stored {size} bytes, expected {expected}")
        return size


def read_rows(path: Path) -> Iterator[dict]:
    with path.open(encoding="utf-8") as stream:
        for line in stream:
            # Producers flush complete rows. A concurrent partial last line can be skipped.
            if line.endswith("\n"):
                yield json.loads(line)


def read_receipts(directory: Path) -> Iterator[Receipt]:
    ledger = directory / "results.jsonl"
    if ledger.is_file():
        for row in read_rows(ledger):
            if row["status"] != "verified_unsat":
                continue
            suffix = f"-{row['part']}" if row.get("part") else ""
            stem = f"{row['case']}-{row['leaf']:05}{suffix}.lrat"
            yield Receipt(
                row["case"], directory / stem, row["proof_bytes"], row["lrat_sha256"],
                row.get("stored_bytes"), row["solver_seconds"], row["checker_seconds"],
            )
        return

    workers = sorted(directory.glob("worker-*.jsonl"))
    if not workers:
        raise ValueError(f"{directory}: no partition or overlap-one ledger")
    for ledger in workers:
        for row in read_rows(ledger):
            if row["status"] != "lrat_verified":
                continue
            yield Receipt(
                "overlap-one", directory / f"r1-{row['index']:03}.lrat",
                row["lrat_bytes"], row["lrat_sha256"], None, row["solve_seconds"],
                row["seconds"] - row["solve_seconds"],
            )


def summarize(directories: list[Path], verify_first: int) -> dict:
    seen = set()
    cases = defaultdict(list)
    for directory in directories:
        for receipt in read_receipts(directory):
            identifier = receipt.path().resolve()
            if identifier in seen:
                raise ValueError(f"{identifier}: duplicate proof record")
            seen.add(identifier)
            cases[receipt.case].append((receipt, receipt.stored_size()))
    rows = [entry for subset in cases.values() for entry in subset]
    start = perf_counter()
    samples = []
    for receipt, _ in rows[:verify_first]:
        validate_proof(receipt.path(), receipt.raw_size, receipt.digest)
        path = receipt.path().resolve()
        samples.append(path.relative_to(ROOT).as_posix() if path.is_relative_to(ROOT) else path.name)
    return {
        "meaning": "accepted proof artifacts, including replay duplicates and refined leaves",
        "by_case": {key: totals(cases[key]) for key in sorted(cases)},
        "overall": totals(rows),
        "hash_checked_samples": samples,
        "hash_check_seconds": round(perf_counter() - start, 3),
    }


def totals(rows: list[tuple[Receipt, int]]) -> dict:
    raw = sum(row.raw_size for row, _ in rows)
    stored = sum(size for _, size in rows)
    return {
        "proof_files": len(rows),
        "declared_distinct_lrat_hashes": len({row.digest for row, _ in rows}),
        "raw_lrat_bytes": raw,
        "stored_lrat_bytes": stored,
        "gzip_files": sum(row.archived_size is not None for row, _ in rows),
        "successful_solver_seconds_sum": round(sum(row.solver_seconds for row, _ in rows), 3),
        "successful_checker_seconds_sum": round(sum(row.checker_seconds for row, _ in rows), 3),
        "largest_raw_lrat_bytes": max((row.raw_size for row, _ in rows), default=0),
    }


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directories", nargs="*", type=Path,
                        help="defaults to overlap one and all partition directories")
    parser.add_argument("--verify-first", type=int, default=0)
    args = parser.parse_args()
    if args.verify_first < 0:
        parser.error("--verify-first must be nonnegative")
    directories = args.directories or [
        ROOT / "portfolio/r1-campaign",
        *sorted(item.parent for item in ROOT.glob("*/partition.json")
                if (item.parent / "results.jsonl").is_file()),
    ]
    print(json.dumps(summarize(directories, args.verify_first), indent=2))


if __name__ == "__main__":
    main()
