"""Check each caller-selected partition manifest with Lean."""

import argparse
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from flat_smoke import LIBRARIES, find_lake, make_checker


REVERSALS = {"p3-01-t": "[2,1,0,6,5,4,3,10,9,8,7,12,11]"}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--case", nargs=2, action="append", metavar=("CASE", "PARTITION"), default=[],
                        help="selected case and its partition.json, once per case")
    parser.add_argument("--r1-summary", type=Path, help="summary.json from the overlap-one dossier")
    args = parser.parse_args()
    if not args.case and args.r1_summary is None:
        parser.error("select at least one generic case or the overlap-one dossier")
    names = [name for name, _ in args.case]
    if len(names) != len(set(names)):
        parser.error("select one partition per case")
    if args.r1_summary is not None:
        if "p1-01" in names:
            parser.error("select the overlap-one case only once")
        args.r1_summary = args.r1_summary.resolve()
        if not args.r1_summary.is_file():
            parser.error(f"overlap-one summary does not exist: {args.r1_summary}")
    manifests = [(name, Path(path).resolve()) for name, path in args.case]
    for name, path in manifests:
        if not path.is_file():
            parser.error(f"manifest for {name} does not exist: {path}")
    lake = find_lake()
    if not lake:
        parser.error("Lean's lake is unavailable")

    failed = []
    with TemporaryDirectory(prefix="tournament-guard-replay-") as temp:
        workspace = Path(temp)
        make_checker(workspace, (*LIBRARIES, "GuardCover", "R1GuardCover"))
        subprocess.run([lake, "build", "check-lrat"], cwd=workspace, check=True)
        target = "R1GuardCover" if args.r1_summary is not None else "GuardCover"
        subprocess.run([lake, "build", target], cwd=workspace, check=True)
        env = os.environ.copy()
        env.pop("TOURNAMENT_GUARD_LEAF_INDEX", None)
        env.pop("TOURNAMENT_GUARD_LEAF_CUBE", None)
        for name, path in manifests:
            print(f"{name} {path}", flush=True)
            env.update(TOURNAMENT_GUARD_ARCHIVE=str(path), TOURNAMENT_GUARD_CASE=name,
                       TOURNAMENT_GUARD_REVERSAL=REVERSALS.get(name, "[]"))
            result = subprocess.run([lake, "env", "lean", "GuardReplay.lean"], cwd=workspace, env=env)
            if result.returncode:
                failed.append(name)
        if args.r1_summary is not None:
            print(f"p1-01 {args.r1_summary}", flush=True)
            env["TOURNAMENT_R1_SUMMARY"] = str(args.r1_summary)
            result = subprocess.run([lake, "env", "lean", "R1GuardReplay.lean"], cwd=workspace, env=env)
            if result.returncode:
                failed.append("p1-01")
    if failed:
        raise SystemExit("guard replay failed for " + ", ".join(failed))


if __name__ == "__main__":
    main()
