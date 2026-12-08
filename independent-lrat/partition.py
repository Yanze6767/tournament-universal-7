"""Certify fixed-anchor leaves partitioned by a mandatory pattern's embeddings."""

import argparse
from collections import defaultdict
from concurrent.futures import ProcessPoolExecutor, as_completed
import gzip
from hashlib import sha256
import json
from pathlib import Path
import shutil
import subprocess
import sys
from time import monotonic, sleep

from arc_clauses import implied_arc_clauses
from encode import Problem, add_dnf, seven_types
from cover import covered_by
from factored import add_factored
from guard_rotation import REVERSAL_CASE, REVERSAL_GUARD, quotient_guard_reversal, quotient_outside_rotation
from placement_support import prune_support
from sat_cases import cases

ROOT = Path(__file__).resolve().parent
EXE = ".exe" if sys.platform == "win32" else ""
SOLVER = Path.home() / f".elan/toolchains/leanprover--lean4---v4.36.0/bin/cadical{EXE}"
CHECKER = ROOT / f"checker/.lake/build/bin/check-lrat{EXE}"


def guarded_cubes(case, owners, rotate=False, reverse_guard=False):
    """Every universal completion is equivalent to one extending a returned cube."""
    problem = Problem(13,case.cube)
    rank,masses = problem.rank(owners)
    required = rank[0]
    if reverse_guard:
        if rotate or case.id != REVERSAL_CASE:
            raise ValueError(f"signed guard reversal applies only to {REVERSAL_CASE}")
        required = owners[REVERSAL_GUARD]
        if owners[((1 << 21) - 1) ^ REVERSAL_GUARD] != required:
            raise ValueError("the reversal guard is not self-converse")
    terms = problem.placements(owners,{required})[required]
    if rotate:
        terms = quotient_outside_rotation(case.cube, terms)
    if reverse_guard:
        terms = quotient_guard_reversal(case.cube, terms)
    children = []
    for index, term in enumerate(terms):
        chars = list(case.cube)
        for literal in term:
            assert chars[abs(literal)-1] == "?"
            chars[abs(literal)-1] = str(int(literal > 0))
        children.append((index,term,"".join(chars)))
    assert terms and () not in terms
    return required, masses[required], children


def split_cube(child, owners, max_free, proved=()):
    index, term, cube = child
    count = cube.count("?") - max_free
    if count <= 0:
        return (), iter(()) if covered_by(cube, proved) else iter((child,))
    problem = Problem(13, cube)
    rank, _ = problem.rank(owners)
    families = problem.placements(owners, set(rank[:5]))
    scores = [0.0] * len(cube)
    for placements in families.values():
        if not placements:
            continue
        positive = [0] * len(cube)
        negative = [0] * len(cube)
        for placement in placements:
            for literal in placement:
                direction = positive if literal > 0 else negative
                direction[abs(literal)-1] += 1
        for i in range(len(cube)):
            scores[i] += min(positive[i], negative[i]) / len(placements)
    candidates = (i for i, c in enumerate(cube) if c == "?")
    variables = sorted(candidates, key=lambda i: (-scores[i], i))[:count]
    def uncovered(bits, directions):
        current = "".join(bits)
        if covered_by(current, proved):
            return
        if len(directions) == count:
            yield index, term, current, directions
            return
        arc = variables[len(directions)]
        for bit in "01":
            bits[arc] = bit
            yield from uncovered(bits, directions + bit)
        bits[arc] = "?"

    return tuple(i+1 for i in variables), uncovered(list(cube), "")


def bounded(argv, log, seconds, payload=None, cap=32<<20):
    start = monotonic()
    with log.open("wb") as output:
        with subprocess.Popen(list(map(str,argv)),stdout=output,stderr=output) as child:
            while child.poll() is None:
                hit_cap = payload and payload.exists() and payload.stat().st_size > cap
                if hit_cap or monotonic()-start >= seconds:
                    child.kill()
                    child.wait()
                    return ("size_limit" if hit_cap else "timeout"),monotonic()-start
                sleep(0.02)
            return child.returncode,monotonic()-start


def build_formula(cube, owners, limit, support, factoring, arc_width):
    problem = Problem(13,cube)
    order, masses = problem.rank(owners)
    chosen = order[:1] if masses[order[0]] == 0 else order[:limit]
    families = problem.placements(owners,set(chosen))
    if support:
        prune_support(families,chosen,support)
    formula = problem.formula()
    selectors = {}
    for pattern in chosen:
        if factoring:
            add_factored(formula,families[pattern])
        else:
            add_dnf(formula,families[pattern],cache=selectors)
    redundant = []
    if arc_width:
        recorded = set()
        for pattern in chosen[:24]:
            for clause in implied_arc_clauses(families[pattern], max_width=arc_width):
                if clause not in recorded:
                    recorded.add(clause)
                    redundant.append((pattern, clause))
                    formula.add(clause)
    return formula, chosen, redundant


def certify(case, child, args):
    index, _, cube, *suffix = child
    part = suffix[0] if suffix else ""
    start = monotonic()
    if start >= args.deadline:
        return {"case":case.id,"leaf":index,"part":part,"status":"campaign_limit"}
    owners,reps = seven_types()
    identifier = f"{case.id}-{index:05}" + ("-" + part if part else "")
    stem = args.output / identifier
    formula, chosen, redundant = build_formula(
        cube, owners, args.patterns, args.support, args.factor, args.arc_clauses)
    cnf, proof = stem.with_suffix(".cnf"),stem.with_suffix(".lrat")
    formula.write(cnf)
    empty = next((index for index, clause in enumerate(formula.clauses, 1) if not clause), None)
    if empty is None:
        code, solve_seconds = bounded(
            [args.solver, "--lrat", cnf, proof], stem.with_suffix(".solve.log"),
            min(args.seconds, args.deadline-monotonic()), proof, args.proof_limit << 20)
    else:
        # An initial empty clause is a valid RUP hint for another empty clause.
        proof.write_bytes(f"{len(formula.clauses)+1} 0 {empty} 0\n".encode("ascii"))
        code, solve_seconds = 20, 0.0
    result = {"case":case.id,"leaf":index,"part":part,"free":cube.count("?"),"cube":cube,
              "codes":[reps[p] for p in chosen],"variables":formula.variables,
              "support":args.support,"factored":args.factor,
              "clauses": len(formula.clauses),"solver_seconds":solve_seconds,
              "proof_bytes":proof.stat().st_size if proof.exists() else 0}
    if empty is not None:
        result["initial_empty_clause"] = empty
    if redundant:
        result["arc_clauses"] = [(reps[pattern], clause) for pattern, clause in redundant]
    if code == 20:
        checklog = stem.with_suffix(".check.log")
        checked,elapsed = bounded([args.checker,cnf,proof],checklog,
                                  min(args.check_seconds,args.deadline-monotonic()))
        valid = checked == 0 and "s VERIFIED UNSAT" in checklog.read_text(encoding="ascii")
        result.update(status="verified_unsat" if valid else f"checker_{checked}",checker_seconds=elapsed)
        if valid:
            result.update(cnf_sha256=sha256(cnf.read_bytes()).hexdigest(),
                          lrat_sha256=sha256(proof.read_bytes()).hexdigest())
            if args.compact:
                compressed = stem.with_suffix(".lrat.gz")
                with proof.open("rb") as source, gzip.open(compressed,"xb",compresslevel=1) as target:
                    shutil.copyfileobj(source,target)
                result["stored_bytes"] = compressed.stat().st_size
    else:
        result["status"] = {10:"sat"}.get(code,str(code))
        if code == 10:
            model = {int(lit) for line in stem.with_suffix(".solve.log").read_text(encoding="ascii").splitlines()
                     if line.startswith("v ") for lit in line[2:].split() if lit != "0"}
            width = len(cube)
            if all(i in model or -i in model for i in range(1, width+1)):
                bits = tuple(i in model for i in range(1, width+1))
                coverage = Problem(13,cube).present(owners,bits)
                result["model_types"] = len(coverage)
                if len(coverage) == 456:
                    result.update(status="universal_candidate", candidate="".join(str(int(b)) for b in bits))
    if args.compact and not result["status"].startswith("checker_"):
        cnf.unlink()
        proof.unlink(missing_ok=True)
    return {**result,"seconds":monotonic()-start}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--ids",nargs="+",required=True)
    parser.add_argument("--output",type=Path,required=True)
    parser.add_argument("--patterns",type=int,default=65)
    parser.add_argument("--support",type=int,default=0,
                        help="filter against the indicated number of rare mandatory types")
    parser.add_argument("--factor",action="store_true")
    parser.add_argument("--arc-clauses",type=int,default=0,choices=range(13),
                        help="add short clauses implied by each selected pattern, up to this width")
    parser.add_argument("--rotation", action="store_true", help="quotient the uniform outer 3-cycle")
    parser.add_argument("--guard-reversal",action="store_true",
                        help=f"quotient the self-converse guard by signed reversal on {REVERSAL_CASE}")
    parser.add_argument("--seconds",type=float,default=4)
    parser.add_argument("--check-seconds",type=float,default=6)
    parser.add_argument("--proof-limit",type=int,default=24,help="per-leaf proof limit in MiB")
    parser.add_argument("--workers",type=int,default=4)
    parser.add_argument("--campaign-seconds",type=int)
    parser.add_argument("--max-tasks",type=int,help="cap the number of unresolved cubes queued in this batch")
    parser.add_argument("--compact",action="store_true",help="keep compressed proofs and regenerate CNFs for replay")
    parser.add_argument("--sample",type=int,default=4,help="stratified sample per case, 0 for all leaves")
    parser.add_argument("--leaves",type=int,nargs="+",help="specific leaf IDs for one case")
    parser.add_argument("--max-free", type=int, default=39, help="subdivide leaves to this width")
    parser.add_argument("--quiet",action="store_true")
    parser.add_argument("--resume", type=Path, nargs="+", default=[])
    parser.add_argument("--solver",type=Path,default=SOLVER)
    parser.add_argument("--checker",type=Path,default=CHECKER)
    args = parser.parse_args()
    schedule = {c.id:c for c in cases()}
    if any(name not in schedule for name in args.ids) or len(set(args.ids)) != len(args.ids):
        parser.error("use unique case IDs from sat_cases.py")
    if args.guard_reversal and (args.rotation or args.ids != [REVERSAL_CASE]):
        parser.error(f"signed guard reversal applies only to {REVERSAL_CASE} alone")
    if args.leaves and len(args.ids) != 1:
        parser.error("use --leaves with exactly one case")
    if args.arc_clauses and args.support:
        parser.error("use unpruned placements to audit extra arc clauses")
    if not 1 <= args.max_free <= 42:
        parser.error("choose a binary-subdivision width from 1 to 42")
    if min(args.seconds,args.check_seconds,args.workers,args.proof_limit,args.patterns) <= 0 or min(args.sample,args.support) < 0:
        parser.error("limits must be positive (sample may be zero)")
    if args.campaign_seconds is not None and args.campaign_seconds < 1:
        parser.error("campaign limit must be positive")
    if args.max_tasks is not None and args.max_tasks < 1:
        parser.error("task limit must be positive")
    for path in (args.solver, args.checker):
        if not path.is_file():
            parser.error(f"executable was not found: {path}")
    args.solver = args.solver.resolve()
    args.checker = args.checker.resolve()
    args.deadline = monotonic()+args.campaign_seconds if args.campaign_seconds else float("inf")
    args.output.mkdir(exist_ok=False)
    owners,reps = seven_types()
    queue = []
    inventory = []
    prior = defaultdict(list)
    for directory in args.resume:
        manifests = {c["case"]: c for c in json.loads((directory / "partition.json").read_text(encoding="utf-8"))}
        for line in (directory / "results.jsonl").read_text(encoding="utf-8").splitlines():
            row = json.loads(line)
            if row["status"] == "verified_unsat" and row.get("support") == 0:
                prior[row["case"], row["leaf"]].append((manifests[row["case"]], row["cube"]))
    for name in args.ids:
        case = schedule[name]
        if args.rotation and not name.endswith(("-c000", "-c111")):
            parser.error("rotation applies only to a uniform outer triangle")
        pattern,mass,children = guarded_cubes(case,owners,args.rotation,args.guard_reversal)
        n = len(children)
        count = min(args.sample,n) if args.sample else n
        indices = args.leaves or [(2*i+1)*n//(2*count) for i in range(count)]
        if len(set(indices)) != len(indices) or not all(0 <= i < n for i in indices):
            parser.error("invalid leaf index list")
        splits = {}
        for i in indices:
            if args.max_tasks is not None and len(queue) >= args.max_tasks:
                break
            ready = [cube for manifest, cube in prior[name, i]
                     if manifest["cube"] == case.cube and manifest["guard_code"] == reps[pattern]
                     and manifest.get("outside_rotation", False) == args.rotation
                     and manifest.get("guard_reversal", False) == args.guard_reversal
                     and tuple(manifest["leaf_literals"][i]) == children[i][1]]
            variables, descend = split_cube(children[i], owners, args.max_free, ready)
            if variables:
                splits[str(i)] = variables
            for desc in descend:
                queue.append((case, desc))
                if args.max_tasks is not None and len(queue) >= args.max_tasks:
                    break
        inventory.append({"case":name,"cube":case.cube,"guard_code":reps[pattern],
                          "guard_mass":mass,"total_leaves":n,"sample_indices":indices,
                          "leaf_literals":[lits for _,lits,_ in children],"splits":splits,
                          "outside_rotation":args.rotation})
        if args.guard_reversal:
            inventory[-1]["guard_reversal"] = True
        print(json.dumps({k:v for k,v in inventory[-1].items() if k not in ("leaf_literals","sample_indices")}),flush=True)
    (args.output / "partition.json").write_text(json.dumps(inventory,indent=2),encoding="utf-8")
    with (args.output / "results.jsonl").open("x",encoding="utf-8") as ledger:
        with ProcessPoolExecutor(max_workers=args.workers,initializer=seven_types) as pool:
            pending = [pool.submit(certify,c,leaf,args) for c,leaf in queue]
            verified = 0
            for completed,future in enumerate(as_completed(pending),1):
                row = future.result()
                line = json.dumps(row)
                ledger.write(line+"\n")
                ledger.flush()
                verified += row["status"] == "verified_unsat"
                if not args.quiet:
                    print(line,flush=True)
                elif completed % 50 == 0 or completed == len(queue):
                    print(json.dumps({"completed":completed,"verified":verified,"total":len(queue)}),flush=True)


if __name__ == "__main__":
    main()
