"""Prototype SAT encoding from explicit pattern embeddings."""

import argparse
from itertools import combinations, permutations, product
import json
from pathlib import Path
import sys
from threading import Timer
from time import perf_counter


ROOT = Path(__file__).resolve().parents[2]
sys.path[:0] = [str(ROOT), str(ROOT / ".deps")]
from check_tournament import canonical_code, from_arc_code, tournament_types


def arc_bits(bits):
    while bits:
        least = bits & -bits
        yield least.bit_length() - 1
        bits ^= least


def base_pattern():
    """The Paley and carousel anchors share vertex 0 and no other labels."""
    vertices = (tuple(range(7)), (0,) + tuple(range(7, 13)))
    directions = ((1, 2, 4), (1, 2, 3))
    known = {}
    for labels, residues in zip(vertices, directions):
        for i, j in combinations(range(7), 2):
            known[labels[i], labels[j]] = (j - i) % 7 in residues
    return known


def automorphism_count(rows):
    classes = {}
    for i, row in enumerate(rows):
        classes.setdefault(sum(row), []).append(i)
    result = 0
    for group in product(*(permutations(block) for block in classes.values())):
        p = [None] * 7
        for source, target in zip(classes.values(), group):
            for x, y in zip(source, target):
                p[x] = y
        result += all(rows[i][j] == rows[p[i]][p[j]] for i, j in combinations(range(7), 2))
    return result


class PlacementGenerator:
    def __init__(self, fixed):
        self.free = tuple(pair for pair in combinations(range(13), 2) if pair not in fixed)
        self.arc = [[0] * 13 for _ in range(13)]
        self.allowed = [[(1 << 13) - 1 ^ (1 << i) for i in range(13)] for _ in range(2)]
        for k, (i, j) in enumerate(self.free, 1):
            self.arc[i][j] = k
            self.arc[j][i] = -k
        for (i, j), direction in fixed.items():
            self.allowed[not direction][i] &= ~(1 << j)
            self.allowed[direction][j] &= ~(1 << i)

    def placements(self, rows):
        terms = set()
        assigned = [-1] * 7
        allowed, arc = self.allowed, self.arc

        def search(todo, domains, positive, negative):
            if not todo:
                terms.add((positive, negative))
                return
            vertex = min(todo, key=lambda v: domains[v].bit_count())
            rest = tuple(v for v in todo if v != vertex)
            for host in arc_bits(domains[vertex]):
                reduced = [domains[v] & allowed[rows[vertex][v]][host] for v in rest]
                if 0 in reduced:
                    continue
                next_domains = list(domains)
                for v, choices in zip(rest, reduced):
                    next_domains[v] = choices
                plus, minus = positive, negative
                for v, target in enumerate(assigned):
                    if target == -1:
                        continue
                    lit = arc[host][target]
                    if not rows[vertex][v]:
                        lit = -lit
                    if lit > 0:
                        plus |= 1 << (lit - 1)
                    if lit < 0:
                        minus |= 1 << (-lit - 1)
                assigned[vertex] = host
                search(rest, next_domains, plus, minus)
                assigned[vertex] = -1

        search(tuple(range(7)), [(1 << 13)-1] * 7, 0, 0)
        return terms


def constrain(fixed, free, term):
    result = dict(fixed)
    for side, is_forward in zip(term, (True, False)):
        result.update((free[i], is_forward) for i in arc_bits(side))
    return result


def cnf_from_families(var_count, families, reverse):
    clauses = []
    nv = var_count
    for family in families:
        if (0, 0) in family:
            continue
        selectors = []
        for pos, neg in sorted(family):
            literals = [k + 1 for k in arc_bits(pos)] + [-k - 1 for k in arc_bits(neg)]
            nv += 1
            selectors.append(nv)
            clauses.extend((-nv, lit) for lit in literals)
            if reverse:
                clauses.append((nv,) + tuple(-lit for lit in literals))
        clauses.append(tuple(selectors))
    return clauses, nv


def cpu_status(solver_name, clauses, seconds, proof):
    from pysat.solvers import Solver

    started = perf_counter()
    model = None
    with Solver(name=solver_name, bootstrap_with=clauses, with_proof=proof is not None) as solver:
        timer = Timer(seconds, solver.interrupt)
        timer.daemon = True
        timer.start()
        try:
            status = solver.solve_limited(expect_interrupt=True)
        finally:
            timer.cancel()
        if status is False and proof is not None:
            lines = solver.get_proof()
            if not lines or lines[-1] != "0":
                lines.append("0")
            proof.write_text("\n".join(lines) + "\n", encoding="ascii")
        if status:
            model = solver.get_model()
        return status, perf_counter()-started, solver.accum_stats(), model


def mass(terms):
    return sum(1 << (21-(plus | minus).bit_count()) for plus, minus in terms)


def write_json(args, data):
    args.output.write_text(json.dumps(data, indent=2) + "\n", encoding="utf-8")


def write_cnf(path, clauses, nv):
    with path.open("w", encoding="ascii", newline="\n") as out:
        out.write(f"p cnf {nv} {len(clauses)}\n")
        for clause in clauses:
            out.write(" ".join(map(str,clause))+" 0\n")


def prepare(args):
    fixed = base_pattern()
    whole = PlacementGenerator(fixed)
    tt = from_arc_code(7, 0)
    tt_cases = sorted(whole.placements(tt), key=lambda t: ((t[0] | t[1]).bit_count(), t))
    if args.tt_index is not None:
        fixed = constrain(fixed, whole.free, tt_cases[args.tt_index])
    generator = PlacementGenerator(fixed)
    patterns = [(code, from_arc_code(7, code)) for code in tournament_types(7)]
    patterns.sort(key=lambda pair: (-automorphism_count(pair[1]), pair[0]))
    selected = [patterns[0], (0, tt)] + [item for item in patterns[1:] if item[0] != 0]
    started = perf_counter()
    results = []
    for code, pattern in selected[:args.prepare_count]:
        placements = generator.placements(pattern)
        results.append(dict(pattern=code, placements=sorted(placements),
                            count=len(placements), mass=mass(placements)))
        if perf_counter()-started >= args.prepare_seconds:
            break
    results.sort(key=lambda r: (r["mass"], r["count"], r["pattern"]))
    result = dict(free=generator.free, fixed=[(i, j, b) for (i, j), b in sorted(fixed.items())],
                  tt_templates=len(tt_cases), tt_index=args.tt_index, families=results,
                  prep_seconds=perf_counter()-started)
    write_json(args, result)
    print(json.dumps({k:v for k,v in result.items() if k != "families"}))
    print(json.dumps([(x["pattern"], x["count"], x["mass"]) for x in results]))


def solve(args):
    data = json.loads(args.formula.read_text(encoding="utf-8"))
    families = data["families"][:args.patterns]
    clauses, nv = cnf_from_families(len(data["free"]), [x["placements"] for x in families], args.reverse)
    if args.cnf is not None:
        write_cnf(args.cnf,clauses,nv)
    status, elapsed, stats, model = cpu_status(args.solver, clauses, args.seconds, args.proof)
    metadata = dict(status=status, seconds=elapsed, stats=stats,
                    vars=nv, clauses=len(clauses), patterns=[r["pattern"] for r in families],
                    model=None if model is None else model[:len(data["free"])])
    write_json(args, metadata)
    print(json.dumps(metadata))


def norm_converse(code):
    rows = from_arc_code(7, code)
    return canonical_code(tuple(zip(*rows)))


def minimal_anchor_terms(free, anchor_families, use_converse):
    index = {pair: i for i, pair in enumerate(free)}

    def image(mask, factor, negate_labels):
        value = 0
        for bit in arc_bits(mask):
            i, j = free[bit]
            a, b = factor*i % 7, j-6
            if negate_labels:
                a, b = -a % 7, -b % 7
            value |= 1 << index[a, b+6]
        return value

    terms = {tuple(term) for family in anchor_families for term in family["placements"]}
    remaining = set(terms)
    classes = []
    while remaining:
        plus, minus = min(remaining)
        orbit = {(image(plus, f, False), image(minus, f, False)) for f in (1,2,4)}
        if use_converse:
            orbit.update((image(minus, f, True), image(plus, f, True)) for f in (1,2,4))
        assert orbit <= terms
        remaining.difference_update(orbit)
        classes.append((plus, minus))
    return classes


def restrict_families(data, plus, minus):
    masked = plus | minus
    families = []
    for x in data["families"]:
        terms = {(p & ~masked,n & ~masked) for p,n in x["placements"]
                 if not ((p & minus) or (n & plus))}
        if (0,0) not in terms:
            families.append((mass(terms),len(terms),x["pattern"],terms))
    families.sort(key=lambda x: x[:3])
    return families


def solve_partitions(args):
    data = json.loads(args.formula.read_text(encoding="utf-8"))
    cases_by_pattern = {f["pattern"]: f for f in data["families"]}
    anchor = data["families"][0]["pattern"] if args.anchor is None else args.anchor
    converse = norm_converse(anchor)
    use_converse = converse in cases_by_pattern
    codes = [anchor] if not use_converse or anchor == converse else [anchor, converse]
    cases = minimal_anchor_terms(tuple(map(tuple,data["free"])),
                                 [cases_by_pattern[code] for code in codes],use_converse)
    if args.list:
        print(json.dumps(dict(anchor=anchor, converse=converse, use_converse=use_converse,
                              cases=len(cases), lengths=[
                              dict(bits=(p | n).bit_count(),pos=p,neg=n) for p,n in cases])))
        return
    cases_to_run = args.only if args.only is not None else range(args.start,len(cases),args.stride)
    if not cases_to_run or any(index < 0 or index >= len(cases) for index in cases_to_run):
        raise ValueError("no such partition indices")
    if args.output.exists():
        raise IOError(f"output exists: {args.output}")
    if args.proof_directory is not None:
        args.proof_directory.mkdir(parents=True,exist_ok=False)
    start = perf_counter()
    rows = []
    for index in cases_to_run:
        plus, minus = cases[index]
        try:
            remaining = args.batch_seconds - (perf_counter()-start)
            if remaining < 0.2:
                break
            families = restrict_families(data,plus,minus)[:args.patterns]
            clauses, nv = cnf_from_families(len(data["free"]),[r[3] for r in families],args.reverse)
            clauses.extend((k+1,) for k in arc_bits(plus))
            clauses.extend((-k-1,) for k in arc_bits(minus))
            stem = None if args.proof_directory is None else args.proof_directory/f"part-{index:03}"
            status, elapsed, stats, model = cpu_status(
                args.solver,clauses,min(remaining,args.seconds),None if stem is None else stem.with_suffix(".drat"))
            if status is False and stem is not None:
                write_cnf(stem.with_suffix(".cnf"),clauses,nv)
            row = dict(index=index,status=status,seconds=elapsed,stats=stats,vars=nv,clauses=len(clauses),
                       patterns=[r[2] for r in families],positive=plus,negative=minus)
            print(json.dumps({key:row[key] for key in ("index","status","seconds","vars","clauses")}),flush=True)
            rows.append(row)
        finally:
            write_json(args,dict(anchor=anchor,converse=converse,use_converse=use_converse,
                                 cases=len(cases),seconds=perf_counter()-start,rows=rows))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    subparsers = parser.add_subparsers(required=True, dest="command")
    prep = subparsers.add_parser("prepare")
    prep.add_argument("--prepare-count", type=int, default=60)
    prep.add_argument("--prepare-seconds", type=float, default=12)
    prep.add_argument("--tt-index", type=int)
    prep.add_argument("output", type=Path)
    run = subparsers.add_parser("solve")
    run.add_argument("formula", type=Path)
    run.add_argument("output", type=Path)
    run.add_argument("--patterns", type=int, default=30)
    run.add_argument("--solver", default="cadical195")
    run.add_argument("--seconds", type=float, default=15)
    run.add_argument("--reverse", action="store_true")
    run.add_argument("--proof", type=Path)
    run.add_argument("--cnf", type=Path)
    partitions = subparsers.add_parser("partitions")
    partitions.add_argument("formula", type=Path)
    partitions.add_argument("output", type=Path)
    partitions.add_argument("--anchor", type=int)
    partitions.add_argument("--patterns", type=int, default=60)
    partitions.add_argument("--solver", default="glucose42")
    partitions.add_argument("--seconds", type=float, default=2)
    partitions.add_argument("--batch-seconds", type=float, default=14)
    partitions.add_argument("--start", type=int, default=0)
    partitions.add_argument("--stride", type=int, default=1)
    partitions.add_argument("--only", nargs="+", type=int)
    partitions.add_argument("--proof-directory", type=Path)
    partitions.add_argument("--reverse", action="store_true")
    partitions.add_argument("--list", action="store_true")
    args = parser.parse_args()
    {"prepare":prepare,"solve":solve,"partitions":solve_partitions}[args.command](args)


if __name__ == "__main__":
    main()
