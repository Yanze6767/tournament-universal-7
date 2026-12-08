"""Replay a bounded sample or one archived flat receipt with the Lean checker."""

import argparse
import gzip
from hashlib import sha256
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory
import tomllib


CHECKER = Path(__file__).resolve().parent
ROOT = CHECKER.parent
SAMPLES = (
    (ROOT / "p2-01-empty-cert", "p2-01-00551-10000"),
    (ROOT / "p2-02-cert", "p2-02-00006"),
)
LIBRARIES = ("Encoding", "OverlapAudit", "PlacementAudit", "PlacementSample", "FlatReceipt",
             "FlatSample", "FastPlacement")


def receipt_stem(row):
    part = row.get("part", "")
    suffix = f"-{part}" if part else ""
    return f"{row['case']}-{row['leaf']:05d}{suffix}"


def prepare_receipt(campaign, stem, output):
    sys.path.insert(0, str(ROOT))
    sys.path.insert(0, str(ROOT / "portfolio"))
    from audit_partition import regenerate_cnf

    with (campaign / "results.jsonl").open(encoding="utf-8") as records:
        matches = [row for row in map(json.loads, filter(str.strip, records))
                   if receipt_stem(row) == stem and row["status"] == "verified_unsat"]
    if not matches:
        raise ValueError(f"{campaign} has no verified UNSAT record for {stem}")
    row = matches[-1]
    if row["support"] or row.get("factored") or row.get("arc_clauses"):
        raise ValueError(f"{stem} must use the unpruned flat recipe without extra arc clauses")
    cube = row["cube"]
    words = row["codes"]
    if len(cube) != 78 or set(cube) - set("01?") or row["free"] != cube.count("?"):
        raise ValueError(f"{stem} has an invalid cube")
    if any(type(code) is not int or not 0 <= code < 2**21 for code in words):
        raise ValueError(f"{stem} has a pattern word outside the 21-bit range")

    dimacs = regenerate_cnf(row, cube)
    archived_cnf = campaign / f"{stem}.cnf"
    if archived_cnf.is_file() and archived_cnf.read_bytes() != dimacs:
        raise ValueError(f"{stem} has differing archived and reconstructed DIMACS")
    archived_gzip = campaign / f"{stem}.lrat.gz"
    if archived_gzip.is_file():
        proof = gzip.decompress(archived_gzip.read_bytes())
    else:
        proof = (campaign / f"{stem}.lrat").read_bytes()
    if len(proof) != row["proof_bytes"]:
        raise ValueError(f"{stem} LRAT length differs from the recorded value")

    for label, content in (("cnf", dimacs), ("lrat", proof)):
        digest = sha256(content).hexdigest()
        if digest != row[f"{label}_sha256"]:
            raise ValueError(f"{stem} {label} digest differs from the recorded value")
        print(f"{stem}.{label} {len(content)} bytes SHA-256 {digest}", flush=True)
        (output / f"{stem}.{label}").write_bytes(content)
    return {
        "TOURNAMENT_FLAT_CUBE": cube,
        "TOURNAMENT_FLAT_WORDS": ",".join(map(str, words)),
        "TOURNAMENT_FLAT_CNF": str(output / f"{stem}.cnf"),
        "TOURNAMENT_FLAT_LRAT": str(output / f"{stem}.lrat"),
    }


def make_checker(workspace, libraries=LIBRARIES):
    lakefile = (CHECKER / "lakefile.toml").read_text(encoding="utf-8")
    existing = {lib["name"] for lib in tomllib.loads(lakefile).get("lean_lib", [])}
    lakefile += "".join(f'\n[[lean_lib]]\nname = "{lib}"\n' for lib in libraries if lib not in existing)
    (workspace / "lakefile.toml").write_text(lakefile, encoding="utf-8")
    shutil.copyfile(CHECKER / "lean-toolchain", workspace / "lean-toolchain")
    for source in CHECKER.glob("*.lean"):
        shutil.copyfile(source, workspace / source.name)


def find_lake():
    lake = shutil.which("lake")
    if lake:
        return lake
    executable = Path.home() / ".elan" / "bin" / ("lake.exe" if os.name == "nt" else "lake")
    return executable if executable.is_file() else None


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("campaign", nargs="?", type=Path, help="folder containing results.jsonl")
    parser.add_argument("stem", nargs="?", help="receipt stem, for example p2-02-00006")
    parser.add_argument("--reference", action="store_true", help="also run the reference enumerator")
    args = parser.parse_args()
    if (args.campaign is None) != (args.stem is None):
        parser.error("give both the campaign folder and the receipt stem")
    samples = SAMPLES if args.campaign is None else [(args.campaign, args.stem)]
    lake = find_lake()
    if not lake:
        parser.error("Lean's lake is unavailable")

    with TemporaryDirectory(prefix="tournament-flat-replay-") as temp:
        workspace = Path(temp)
        make_checker(workspace)
        prepared = [prepare_receipt(campaign, stem, workspace) for campaign, stem in samples]
        # FlatReceipt imports the verification API from the existing executable root.
        subprocess.run([lake, "build", "check-lrat"], cwd=workspace, check=True)
        subprocess.run([lake, "build", "FastPlacement", "FlatSample"], cwd=workspace, check=True)
        for receipt in prepared:
            env = {**os.environ, **receipt, "TOURNAMENT_FLAT_REFERENCE": str(int(args.reference))}
            subprocess.run([lake, "env", "lean", "FlatReplay.lean"], cwd=workspace, env=env, check=True)


if __name__ == "__main__":
    main()
