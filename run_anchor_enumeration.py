"""Run every regular-anchor template under a specified time limit."""

import argparse
from collections import defaultdict
from concurrent.futures import ThreadPoolExecutor, as_completed
import json
from pathlib import Path
import subprocess
from time import monotonic

from check_tournament import coverage_counts, from_arc_code, parse_tournament
from regular_anchors import regular_schedule


ROOT = Path(__file__).resolve().parent


def run_one(name, cube, requirement, seconds, operation, sieve, deadline):
    start = monotonic()
    available = deadline-start
    if available < 1:
        return {"anchor": name, "status": "campaign_limit", "sieve": sieve}
    seconds = min(seconds, int(available)) if available < seconds else seconds
    argv = [str(ROOT / "anchor_enumeration.exe"), str(ROOT / "local_catalog.bin"),
            str(ROOT / "local_representatives.txt"), cube, requirement, str(seconds), operation, *map(str, sieve)]
    try:
        result = subprocess.run(argv, capture_output=True, text=True, check=True, timeout=seconds+5)
    except subprocess.TimeoutExpired:
        return {"anchor": name, "status": "external_timeout", "sieve": sieve, "seconds": monotonic()-start}
    elapsed = monotonic()-start
    row = json.loads(result.stdout)
    if row["checked"]:
        bits = row["bits"]
        assert all(a == "?" or a == b for a, b in zip(cube, bits, strict=True))
        observed = coverage_counts(parse_tournament(bits))
        if requirement == "source-free":
            observed = [c for c in observed if all(sum(r) < 6 for r in from_arc_code(7, c))]
        assert len(observed) == row["best"]
    return {"anchor": name, "cube": cube, "seconds": elapsed, "sieve": sieve, **row}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source-free", action="store_true")
    parser.add_argument("--estimate", action="store_true")
    parser.add_argument("--fix-converse", action="store_true")
    parser.add_argument("--normalize-outside", action="store_true")
    parser.add_argument("--sieve", nargs=4, type=int, metavar=("WIDTH", "START", "COUNT", "FILTERS"))
    parser.add_argument("--sieve-batch", type=int, default=128)
    parser.add_argument("--resume", nargs="+", type=Path, default=[])
    parser.add_argument("--seconds", type=int, default=20)
    parser.add_argument("--campaign-seconds", type=int)
    parser.add_argument("--workers", type=int, default=4)
    parser.add_argument("--ids", nargs="+")
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    if min(args.seconds, args.workers, args.sieve_batch) < 1:
        parser.error("limits must be positive")
    if args.campaign_seconds is not None and args.campaign_seconds < 1:
        parser.error("campaign limit must be positive")
    if args.source_free and (args.fix_converse or args.normalize_outside):
        parser.error("these options are implemented for the 13-vertex search")
    if args.resume and not args.sieve:
        parser.error("resuming requires a shard search")
    requirement = "source-free" if args.source_free else "all"
    operation = "sieve" if args.sieve else "estimate" if args.estimate else "search"
    schedule = dict(regular_schedule(12, False) if args.source_free
                    else regular_schedule(13, True, args.fix_converse, args.normalize_outside))
    anchors = (list(schedule) if not args.ids
               else [a for item in args.ids for a in schedule if a == item or a.startswith(item+"-")])
    if args.ids and any(not any(a == item or a.startswith(item+"-") for a in schedule)
                        for item in args.ids):
        parser.error("invalid template id")
    if set(anchors) - schedule.keys() or len(set(anchors)) != len(anchors):
        parser.error("invalid or duplicate template id")
    completed = defaultdict(list)
    previous_schedules = [dict(regular_schedule(13, True, reversal, outside))
                          for reversal in (False,True) for outside in (False,True)]
    for path in args.resume:
        for line in path.read_text().splitlines():
            row = json.loads(line)
            if row["status"] in {"closed", "shards_closed"}:
                width, start, count, _ = row["sieve"]
                assert row["shards_done"] == count
                name = row["anchor"]
                cube = row.get("cube")
                if cube is None and name in schedule:
                    candidates = {plan[name] for plan in previous_schedules
                                  if name in plan and plan[name].count("?") == row["free"]}
                    if len(candidates) == 1:
                        cube, = candidates
                if name in schedule and cube == schedule[name]:
                    completed[name, cube, width].append((start,start+count))
    steps = []
    for name in anchors:
        if args.sieve:
            width, start, count, filters = args.sieve
            if not 6 <= width <= min(26,schedule[name].count("?")) or not 2 <= filters <= 32:
                parser.error("invalid shard width or filter count")
            total = 1 << (schedule[name].count("?") - width)
            end = start + count if count else total
            if not 0 <= start < end <= total:
                parser.error("invalid shard range")
            gaps = []
            for left, right in sorted(completed[name, schedule[name], width]):
                if right <= start or left >= end:
                    continue
                if start < left:
                    gaps.append((start,left))
                start = max(start,right)
            if start < end:
                gaps.append((start,end))
            for left, right in gaps:
                steps.extend((name, (width, i, min(args.sieve_batch,right-i), filters))
                             for i in range(left, right, args.sieve_batch))
        else:
            steps.append((name, ()))
    deadline = monotonic() + args.campaign_seconds if args.campaign_seconds else float("inf")
    with args.output.open("x", encoding="utf-8") as ledger, ThreadPoolExecutor(max_workers=args.workers) as workers:
        jobs = [workers.submit(run_one, name, schedule[name], requirement, args.seconds, operation, sieve, deadline)
                for name, sieve in steps]
        for job in as_completed(jobs):
            line = json.dumps(job.result())
            print(line, flush=True)
            ledger.write(line + "\n")
            ledger.flush()


if __name__ == "__main__":
    main()
