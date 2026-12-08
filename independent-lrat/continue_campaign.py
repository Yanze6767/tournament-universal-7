"""Resume independent LRAT searches from all matching on-disk ledgers."""

import argparse
from collections import defaultdict
import json
from pathlib import Path
import shutil
import subprocess
import sys
from time import monotonic, strftime

from guard_rotation import REVERSAL_CASE
from partition import CHECKER, SOLVER
from sat_cases import cases
ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT / "portfolio"))
from audit_partition import exhaustive_parts


def rotation(name):
    return name.startswith("p4-") and name.endswith(("-c000","-c111"))


def json_rows(file):
    with file.open(encoding="utf-8") as rows:
        for line in rows:
            if line.endswith("\n"):
                yield json.loads(line)


def read_case(name, cube, reverse_guard=False):
    """Read completed certificates, and use prior attempts to prioritize retries."""
    proof_sets = defaultdict(set)
    attempted = defaultdict(list)
    runs = []
    provenance = None
    for manifest in sorted(ROOT.glob("*/partition.json")):
        ledger = manifest.parent / "results.jsonl"
        if not ledger.exists():
            continue
        records = json.loads(manifest.read_text(encoding="utf-8"))
        matching = [entry for entry in records if entry["case"] == name and
                    entry["cube"] == cube and entry.get("outside_rotation",False) == rotation(name)
                    and entry.get("guard_reversal",False) == reverse_guard]
        if not matching:
            continue
        entry, = matching
        key = (entry["guard_code"], entry["leaf_literals"])
        if provenance is None:
            provenance = key
        assert provenance == key
        runs.append(manifest.parent)
        for row in json_rows(ledger):
            if row["case"] != name:
                continue
            index = row["leaf"]
            if row["status"] == "universal_candidate":
                raise RuntimeError(f"Universal candidate in {ledger} leaf {index}")
            if row["status"] == "campaign_limit" or row.get("support") != 0:
                continue
            part = row.get("part","")
            arcs = entry.get("splits",{}).get(str(index),[])
            assert len(arcs) == len(part)
            if row["status"] == "verified_unsat":
                proof_sets[index].add(tuple(sorted((v if b == "1" else -v
                                                     for v,b in zip(arcs,part)),key=abs)))
            else:
                attempted[index].append((row["free"], len(row["codes"]), row["status"]))
    if provenance is None:
        return None, (), {}, {}
    return len(provenance[1]), runs, proof_sets, attempted


def next_wave(name, count, proofs, attempted):
    if count is None:
        return 24,70,None
    pending = [i for i in range(count) if not exhaustive_parts(proofs[i])]
    if not pending:
        return 0,0,[]
    fresh = [i for i in pending if not attempted[i]]
    if fresh:
        return 24,70,fresh[:200]
    by_width = defaultdict(list)
    for index in pending:
        least = min(width for width, _, _ in attempted[index])
        if least > 18:
            retry_width = max(18, min(22, least - 2))
            patterns = 85 + (22 - retry_width) * 15
        else:
            most = max(n for width, n, _ in attempted[index] if width == least)
            if most < 456:
                retry_width = least
                patterns = 456
            else:
                retry_width = max(0, least - 1)
                patterns = 456
            if not retry_width:
                raise RuntimeError(f"Full pattern formula still failed on final assignments in {name}:{index}")
        by_width[retry_width,patterns].append(index)
    (limit,patterns), indices = max(by_width.items(),key=lambda item:(item[0][0],len(item[1])))
    return limit,patterns,indices[:100]


def launch(name, width, count, leaves, dirs, args, dest, workers):
    deep_retry = count == 456
    argv = [sys.executable,"-B",str(ROOT / "partition.py"),"--ids",name,"--sample","0",
            "--max-free",str(width),"--workers",str(workers),"--patterns",str(count),
            "--seconds", "25" if deep_retry else "10",
            "--check-seconds","20" if deep_retry else "12",
            "--proof-limit","96" if deep_retry else "48","--compact",
            "--max-tasks", "4000", "--campaign-seconds",str(args.wave_seconds),
            "--solver",str(args.solver.resolve()),"--checker",str(args.checker.resolve()),
            "--quiet","--output",str(dest)]
    if rotation(name):
        argv.append("--rotation")
    if args.guard_reversal and name == REVERSAL_CASE:
        argv.append("--guard-reversal")
    if leaves is not None:
        argv.extend(["--leaves",*map(str,leaves)])
    if dirs:
        argv.extend(["--resume",*map(str,dirs)])
    with args.log.open("ab") as log:
        return subprocess.run(argv, cwd=ROOT, stdout=log, stderr=log, check=False).returncode


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--workers",type=int,default=12)
    parser.add_argument("--idle-audit-workers",type=int,default=0,
                        help="additional solver workers while no independent audit is writing")
    parser.add_argument("--wave-seconds",type=int,default=360)
    parser.add_argument("--waves",type=int,default=0,help="0 means keep running")
    parser.add_argument("--cases",nargs="+")
    parser.add_argument("--plan",action="store_true")
    parser.add_argument("--guard-reversal",action="store_true",
                        help=f"use the signed self-converse guard partition for {REVERSAL_CASE}")
    parser.add_argument("--label",default="campaign",help="identify this supervisor in run directories")
    parser.add_argument("--log",type=Path,default=ROOT / "continuous.log")
    parser.add_argument("--stop-file",type=Path,default=ROOT / "STOP-CAMPAIGN")
    parser.add_argument("--solver",type=Path,default=SOLVER)
    parser.add_argument("--checker",type=Path,default=CHECKER)
    args = parser.parse_args()
    priority = sorted((c for c in cases() if c.id != "p1-01"),
                      key=lambda c:(c.overlap != 2,not rotation(c.id), c.cube.count("?"),c.id))
    if args.cases:
        priority = [c for c in priority if c.id in args.cases]
        assert {c.id for c in priority} == set(args.cases)
    if not priority or min(args.workers,args.wave_seconds) < 1 or min(args.waves,args.idle_audit_workers) < 0:
        parser.error("positive worker limits and valid cases required")
    if not args.label or any(not (char.isascii() and (char.isalnum() or char == "-")) for char in args.label):
        parser.error("choose a label containing only ASCII letters, digits, and hyphens")
    elapsed = monotonic()
    run_number = 0
    active = {c.id for c in priority}
    while active:
        for case in priority:
            if case.id not in active:
                continue
            name = case.id
            reverse_guard = args.guard_reversal and name == REVERSAL_CASE
            count, dirs, proofs, attempted = read_case(name,case.cube,reverse_guard)
            width,patterns,pending = next_wave(name,count,proofs,attempted)
            auditing = any((ROOT / "completed-audits").glob("*.running"))
            workers = args.workers if auditing else args.workers + args.idle_audit_workers
            summary = {"case":name,"certified":sum(exhaustive_parts(p) for p in proofs.values()),
                       "guards":count,"next_width":width,"next_patterns":patterns,
                       "next_guards":None if pending is None else len(pending),
                       "elapsed":monotonic()-elapsed,
                       "state": "closed" if not width else "solving", "workers": workers}
            if reverse_guard:
                summary["guard_reversal"] = True
            print(json.dumps(summary),flush=True)
            if not width:
                active.remove(name)
                continue
            if args.plan:
                continue
            if shutil.disk_usage(ROOT).free < 12*(1<<30):
                raise RuntimeError("Less than 12 GiB remains for safe proof generation and verification")
            if args.stop_file.exists():
                return
            run_number += 1
            dest = ROOT / f"wave-{strftime('%Y%m%d-%H%M%S')}-{args.label}-{run_number:04d}-{name}"
            code = launch(name,width,patterns,pending,dirs,args,dest,workers)
            if code:
                raise RuntimeError(f"worker exited {code}, see {args.log}")
            if args.waves and run_number >= args.waves:
                return
        if args.plan:
            return


if __name__ == "__main__":
    main()
