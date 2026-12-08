"""Continuously run the independent encoding/LRAT audit on closed cases."""

import argparse
import json
from pathlib import Path
import subprocess
import sys
from time import sleep

from continue_campaign import read_case
from guard_rotation import REVERSAL_CASE
from partition import CHECKER
from sat_cases import cases


ROOT = Path(__file__).resolve().parent


def audit_summary(case, log):
    with log.open(encoding="utf-8") as lines:
        header = json.loads(next(lines))
        guards = header["independently_verified_guard_counts"][case]
        if guards < 1 or header["receipt_covered_leaves"][case] != guards:
            raise ValueError(f"guard cover is incomplete in {log}")
        accepted = proof_bytes = 0
        for line in lines:
            receipt = json.loads(line)
            if receipt["case"] != case or receipt["verified_lrat"] is not True:
                raise ValueError(f"unverified or unrelated receipt in {log}")
            accepted += 1
            proof_bytes += receipt["lrat_bytes"]
        if accepted < guards:
            raise ValueError(f"fewer certificates than guards in {log}")
    return {"guards": guards, "fresh_lean_checks": accepted, "lrat_bytes": proof_bytes}


def audit(case, directories, destination, workers, checker):
    first,*other = directories
    auditor = ROOT / "portfolio" / "audit_partition.py"
    argv = [sys.executable,"-B",str(auditor),"audit",str(first),"--case",case,
            "--require-complete","--workers",str(workers),"--checker",str(checker.resolve())]
    if other:
        argv.extend(["--also",*map(str,other)])
    log = destination.with_suffix(".running")
    print(json.dumps({"case":case,"stage":"auditing","runs":len(directories)}),flush=True)
    with log.open("wb") as output:
        answer = subprocess.run(argv,cwd=ROOT,stdout=output,stderr=output,check=False)
    if answer.returncode:
        log.replace(destination.with_suffix(".failed"))
        raise RuntimeError(f"audit failed for {case}, see {destination.with_suffix('.failed')}")
    summary = audit_summary(case, log)
    log.replace(destination)
    return summary


if __name__ == "__main__":
    from audit_partition import exhaustive_parts
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--workers",type=int,default=3)
    parser.add_argument("--follow",action="store_true")
    parser.add_argument("--case",action="append",help="restrict to a case; repeat for several")
    parser.add_argument("--guard-reversal",action="store_true",
                        help=f"audit the signed self-converse guard partition for {REVERSAL_CASE}")
    parser.add_argument("--checker",type=Path,default=CHECKER)
    parser.add_argument("--stop-file",type=Path,default=ROOT / "STOP-CAMPAIGN")
    args = parser.parse_args()
    if not args.checker.is_file() or args.workers < 1:
        parser.error("provide a built Lean checker and at least one worker")
    output = ROOT / "completed-audits"
    output.mkdir(exist_ok=True)
    schedule = [c for c in cases() if c.id not in ("p1-01","p2-02")]
    if args.case:
        if not set(args.case) <= {case.id for case in schedule}:
            parser.error("choose generic cases audited by this monitor")
        schedule = [case for case in schedule if case.id in args.case]
    verified = set()
    while not args.stop_file.exists():
        outstanding = 0
        for case in schedule:
            if args.stop_file.exists():
                break
            reverse_guard = args.guard_reversal and case.id == REVERSAL_CASE
            suffix = ".guard-reversal.jsonl" if reverse_guard else ".jsonl"
            target = output / (case.id+suffix)
            if case.id in verified:
                continue
            if target.exists():
                audit_summary(case.id, target)
                verified.add(case.id)
                continue
            outstanding += 1
            count, sources, proofs, _ = read_case(case.id,case.cube,reverse_guard)
            if count is None or not all(exhaustive_parts(proofs[i]) for i in range(count)):
                continue
            stats = audit(case.id,sources,target,args.workers,args.checker)
            verified.add(case.id)
            print(json.dumps({"case":case.id,"stage":"complete", **stats}),flush=True)
            outstanding -= 1
        if not args.follow or not outstanding:
            break
        sleep(30)
    if len(verified) == len(schedule):
        print(json.dumps({"stage": "all_scheduled_cases_audited", "cases": sorted(verified)}),flush=True)
