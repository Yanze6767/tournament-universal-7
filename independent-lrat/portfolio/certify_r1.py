"""Run bounded CaDiCaL and Lean LRAT checks for the 78 order-13 r=1 cases."""

import argparse
from concurrent.futures import ProcessPoolExecutor, as_completed
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryFile
from time import perf_counter

from portfolio import (
    arc_bits, cnf_from_families, minimal_anchor_terms, norm_converse,
    restrict_families, write_cnf,
)


def solve_cadical(executable, cnf, lrat, deadline, limit):
    with TemporaryFile() as log, subprocess.Popen(
        [str(executable), "--quiet", "--lrat", str(cnf), str(lrat)],
        stdout=log, stderr=subprocess.STDOUT,
    ) as solver:
        while True:
            timeout = deadline-perf_counter()
            try:
                if timeout <= 0:
                    raise subprocess.TimeoutExpired(solver.args, timeout)
                return_code = solver.wait(timeout=min(timeout,0.025))
            except subprocess.TimeoutExpired:
                if lrat.exists() and lrat.stat().st_size > limit:
                    solver.kill()
                    solver.wait()
                    return "proof_size_limit", ""
                if perf_counter() >= deadline:
                    solver.kill()
                    solver.wait()
                    return "solver_timeout", ""
                continue
            log.seek(0)
            transcript = log.read().decode("utf-8", errors="replace").strip()
            if lrat.exists() and lrat.stat().st_size > limit:
                return "proof_size_limit", transcript
            if return_code == 20 and "s UNSATISFIABLE" in transcript:
                return "unsat", transcript
            if return_code == 10 and "s SATISFIABLE" in transcript:
                return "sat", transcript
            return "solver_error", transcript


def parts(data):
    anchor = 65538
    families = {f["pattern"]:f for f in data["families"]}
    converse = norm_converse(anchor)
    assert converse == 524416
    assert len(families[anchor]["placements"]) == len(families[converse]["placements"]) == 234
    terms = minimal_anchor_terms(tuple(map(tuple,data["free"])),
                                 [families[anchor],families[converse]],True)
    lengths = [(a | b).bit_count() for a,b in terms]
    assert len(terms) == 78 and lengths.count(12) == 76 and lengths.count(9) == 2
    return terms


def worker(config, selected, campaign_deadline):
    args = argparse.Namespace(**config)
    data = json.loads(args.families.read_text(encoding="utf-8"))
    terms = parts(data)
    rows = []
    receipt = args.output/f"worker-{selected[0]:03}.jsonl"
    with receipt.open("x",encoding="utf-8") as out:
        for index in selected:
            start = perf_counter()
            if campaign_deadline-start < 0.15:
                break
            plus, minus = terms[index]
            families = restrict_families(data,plus,minus)[:args.patterns]
            clauses,nv = cnf_from_families(len(data["free"]),[f[3] for f in families],False)
            clauses.extend((k+1,) for k in arc_bits(plus))
            clauses.extend((-k-1,) for k in arc_bits(minus))
            stem = args.output/f"r1-{index:03}"
            cnf,proof = stem.with_suffix(".cnf"),stem.with_suffix(".lrat")
            write_cnf(cnf,clauses,nv)
            cutoff = min(campaign_deadline,perf_counter()+args.solver_seconds)
            limit = args.size_limit-cnf.stat().st_size
            if limit <= 0:
                status,solver_log = "cnf_size_limit",""
            else:
                status,solver_log = solve_cadical(args.cadical,cnf,proof,cutoff,limit)
            solver_elapsed = perf_counter()-start
            checker_log = ""
            if status == "unsat":
                remaining = max(0.05,min(campaign_deadline-perf_counter(),args.check_seconds))
                try:
                    checker = subprocess.run([str(args.checker),str(cnf),str(proof)],
                                             timeout=remaining,capture_output=True,text=True)
                    checker_log = checker.stdout.strip()+"\n"+checker.stderr.strip()
                    status = ("lrat_verified" if checker.returncode == 0
                              and checker.stdout.strip() == "s VERIFIED UNSAT" else "checker_failed")
                except subprocess.TimeoutExpired:
                    status = "checker_timeout"
            elapsed = perf_counter()-start
            row = dict(index=index,status=status,seconds=elapsed,solve_seconds=solver_elapsed,
                       fixed=[plus,minus],patterns=[f[2] for f in families],variables=nv,
                       clauses=len(clauses),cnf_bytes=cnf.stat().st_size,
                       cnf_sha256=sha256(cnf.read_bytes()).hexdigest())
            if proof.exists():
                row["lrat_bytes"] = proof.stat().st_size
                if status in {"lrat_verified","checker_failed","checker_timeout"}:
                    row["lrat_sha256"] = sha256(proof.read_bytes()).hexdigest()
                else:
                    proof.unlink()
            if status not in {"lrat_verified","checker_timeout"}:
                row.update(solver=solver_log,checker=checker_log)
            print(json.dumps(row),file=out,flush=True)
            print(f"{index:03} {status} {elapsed:.2f}s",flush=True)
            rows.append(row)
    return rows


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("families",type=Path)
    parser.add_argument("output",type=Path)
    parser.add_argument("--cadical",type=Path,required=True)
    parser.add_argument("--checker",type=Path,required=True)
    parser.add_argument("--workers",type=int,default=6)
    parser.add_argument("--budget",type=float,default=175)
    parser.add_argument("--solver-seconds",type=float,default=4)
    parser.add_argument("--check-seconds",type=float,default=4)
    parser.add_argument("--patterns",type=int,default=60)
    parser.add_argument("--size-limit",type=int,default=12_500_000)
    parser.add_argument("--only",nargs="+",type=int)
    args = parser.parse_args()
    selected = args.only if args.only is not None else list(range(78))
    assert len(selected) == len(set(selected)) and all(0 <= i < 78 for i in selected)
    args.output.mkdir(exist_ok=False)
    config = vars(args)
    workers = min(args.workers,len(selected))
    deadline = perf_counter()+args.budget/workers
    with ProcessPoolExecutor(max_workers=workers) as pool:
        pending = [pool.submit(worker,config,selected[i::workers],deadline) for i in range(workers)]
        results = [row for done in as_completed(pending) for row in done.result()]
    with (args.output/"summary.json").open("x",encoding="utf-8") as out:
        print(json.dumps(dict(selected=selected, rows=sorted(results,key=lambda r:r["index"])),
                         indent=2),file=out)
    print(f"verified {sum(r['status']=='lrat_verified' for r in results)}/{len(selected)}")


if __name__ == "__main__":
    main()
