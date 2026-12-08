"""Audit compact SAT partition receipts via independently generated injections."""

import argparse
from collections import Counter
from concurrent.futures import ProcessPoolExecutor, as_completed
from functools import cache
import gzip
from hashlib import sha256
from io import BytesIO
from itertools import combinations, permutations, product
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
from time import perf_counter

from audit_r1 import labelled_words
from portfolio import PlacementGenerator, from_arc_code, tournament_types

sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
from sat_cases import cases


EDGES = tuple(combinations(range(13),2))
EDGE_ID = {edge:i+1 for i,edge in enumerate(EDGES)}
PATTERN_EDGES = tuple(combinations(range(7),2))


def placements_by_injection(cube,code):
    assert 0 <= code < 2**21
    fixed = {pair:c == "1" for pair,c in zip(EDGES,cube,strict=True) if c != "?"}
    oracle = PlacementGenerator(fixed)
    arc_ids = tuple(EDGE_ID[e] for e in oracle.free)
    words = oracle.placements(from_arc_code(7,code))
    result = []
    for upward,downward in words:
        literals = []
        for i,arc in enumerate(arc_ids):
            if upward & (1 << i):
                literals.append(arc)
            elif downward & (1 << i):
                literals.append(-arc)
        result.append(tuple(literals))
    return sorted(result)


def independently_quotient_rotation(cube, literals):
    all_terms = set(literals)
    actions = []
    for shift in range(3):
        permutation = (0,1,2,3,4,5,6,7,8,9,*(10+(i+shift)%3 for i in range(3)))
        action = {}
        for a,b in EDGES:
            x,y = permutation[a],permutation[b]
            source = EDGE_ID[a,b]
            target = EDGE_ID[min(x,y),max(x,y)]
            original = cube[source-1]
            expected = original if original == "?" else str(int(original) ^ (x > y))
            assert cube[target-1] == expected
            action[source] = target if x < y else -target
            action[-source] = -action[source]
        actions.append(action)
    reps = set()
    for term in all_terms:
        orbit = {tuple(sorted((action[lit] for lit in term),key=abs)) for action in actions}
        assert orbit <= all_terms
        reps.add(min(orbit))
    return sorted(reps)


def independently_quotient_reversal(cube, literals):
    fixed = {(u,v) if bit == "1" else (v,u)
             for (u,v),bit in zip(EDGES,cube,strict=True) if bit != "?"}
    vertices = tuple(range(13))
    out = Counter(u for u,_ in fixed)
    into = Counter(v for _,v in fixed)
    domains = {u:tuple(v for v in vertices if (out[u],into[u]) == (into[v],out[v]))
               for u in vertices}
    order = sorted(vertices,key=lambda u:len(domains[u]))
    images = {}

    def maps(depth, unused):
        if depth == len(vertices):
            yield tuple(images[u] for u in vertices)
            return
        u = order[depth]
        for v in domains[u]:
            if v in unused and all(
                ((u,a) in fixed) == ((b,v) in fixed) and ((a,u) in fixed) == ((v,b) in fixed)
                for a,b in images.items()
            ):
                images[u] = v
                yield from maps(depth+1,unused-{v})
                del images[u]

    permutation, = maps(0,set(vertices))
    assert all(permutation[permutation[u]] == u for u in vertices)
    assert {(permutation[v],permutation[u]) for u,v in fixed} == fixed

    def image(term):
        mapped = []
        for lit in term:
            u,v = EDGES[abs(lit)-1]
            start,end = (u,v) if lit > 0 else (v,u)
            a,b = permutation[end],permutation[start]
            mapped.append(EDGE_ID[a,b] if a < b else -EDGE_ID[b,a])
        return tuple(sorted(mapped,key=abs))

    family = set(literals)
    assert len(family) == len(literals)
    assert {image(term) for term in family} == family
    return sorted({min(term,image(term)) for term in family})


def check_guard_inventory(record, cube):
    assert cube == record["cube"]
    literals = placements_by_injection(cube,record["guard_code"])
    assert literals and () not in literals
    reverse_guard = record.get("guard_reversal",False)
    assert type(reverse_guard) is bool
    if record.get("outside_rotation",False):
        assert not reverse_guard
        literals = independently_quotient_rotation(cube,literals)
    if reverse_guard:
        code = record["guard_code"]
        assert record["case"] == "p3-01-t" and code == 175
        assert (((1 << len(PATTERN_EDGES))-1) ^ code) in labelled_words(code)
        literals = independently_quotient_reversal(cube,literals)
    assert literals == list(map(tuple,record["leaf_literals"]))
    assert len(literals) == record["total_leaves"]
    return literals


def fix_guard(cube,literals):
    result = list(cube)
    for lit in literals:
        assert result[abs(lit)-1] == "?"
        result[abs(lit)-1] = "1" if lit > 0 else "0"
    return "".join(result)


def regenerate_cnf(row, cube):
    assert row["support"] == 0, "audit supports the unpruned exact formula"
    codes = row["codes"]
    assert len(codes) == len(set(codes))
    units = [(i if v == "1" else -i,) for i,v in enumerate(cube,1) if v != "?"]
    body = BytesIO()
    nclauses = 0
    nvars = len(EDGES)

    def write(clause):
        nonlocal nclauses
        nclauses += 1
        body.write((" ".join(map(str,clause))+" 0\n").encode("ascii"))

    def fresh():
        nonlocal nvars
        nvars += 1
        return nvars

    def encode_trie(terms):
        # The independent term list is inserted into a trie. A terminal
        # child absorbs all extensions since the prefix itself suffices.
        frequency = Counter(abs(lit) for term in terms for lit in term)
        trie = {}
        for term in terms:
            at = trie
            for lit in sorted(term,key=lambda x:(-frequency[abs(x)],abs(x),x)):
                at = at.setdefault(lit,{})
            at[None] = True

        def emit(node, prefix):
            if None in node:
                return
            ordered = sorted(node)
            if len(ordered) == 1:
                lit, = ordered
                write(prefix+(lit,))
                emit(node[lit],prefix)
                return
            children = []
            for lit in ordered:
                child = fresh()
                children.append(child)
                write((-child,lit))
                emit(node[lit],(-child,))
            write(prefix+tuple(children))

        emit(trie,())

    for unit in units:
        write(unit)
    extra = {}
    for code, clause in row.get("arc_clauses", []):
        assert code in codes
        assert clause and len(clause) <= 12
        assert list(map(abs, clause)) == sorted(set(map(abs, clause)))
        assert all(1 <= abs(literal) <= len(cube) and cube[abs(literal)-1] == "?" for literal in clause)
        extra.setdefault(code, []).append(frozenset(clause))
    witnesses = {}
    for code in codes:
        choices = placements_by_injection(cube,code)
        for clause in extra.get(code, []):
            assert choices and all(not clause.isdisjoint(term) for term in choices)
        if row.get("factored",False):
            encode_trie(choices)
            continue
        if () in choices:
            continue
        heads = []
        for term in choices:
            selector = witnesses.get(term)
            if selector is None:
                selector = fresh()
                witnesses[term] = selector
                for lit in term:
                    write((-selector,lit))
            heads.append(selector)
        write(heads)
    for _, clause in row.get("arc_clauses", []):
        write(clause)
    assert nclauses == row["clauses"] and nvars == row["variables"]
    return f"p cnf {nvars} {nclauses}\n".encode("ascii")+body.getvalue()


def verify_leaf(campaign,row,cube,checker,split):
    start = perf_counter()
    assert row["free"] == cube.count("?") and row["cube"] == cube
    cnf = regenerate_cnf(row,cube)
    cnf_digest = sha256(cnf).hexdigest()
    assert cnf_digest == row["cnf_sha256"]
    part = row.get("part","")
    part_suffix = "-" + part if part else ""
    base = campaign/f"{row['case']}-{row['leaf']:05}{part_suffix}"
    exact_cnf = base.with_suffix(".cnf")
    if exact_cnf.exists():
        assert exact_cnf.read_bytes() == cnf
    compact = base.with_suffix(".lrat.gz")
    if compact.exists():
        assert compact.stat().st_size == row["stored_bytes"]
        with gzip.open(compact,"rb") as proof:
            lrat = proof.read()
    else:
        lrat = base.with_suffix(".lrat").read_bytes()
    assert len(lrat) == row["proof_bytes"]
    lrat_digest = sha256(lrat).hexdigest()
    assert lrat_digest == row["lrat_sha256"]
    if checker:
        with TemporaryDirectory(prefix="check-tournament-lrat-") as tmp:
            formula_file = Path(tmp)/"leaf.cnf"
            proof_file = Path(tmp)/"leaf.lrat"
            formula_file.write_bytes(cnf)
            proof_file.write_bytes(lrat)
            result = subprocess.run((str(checker.resolve()),str(formula_file),str(proof_file)),
                                    check=True,timeout=30,capture_output=True,text=True)
            assert result.stdout.strip() == "s VERIFIED UNSAT"
    return dict(case=row["case"],leaf=row["leaf"],part=part,split=split,
                cnf_bytes=len(cnf),cnf_sha256=cnf_digest,lrat_bytes=len(lrat),lrat_sha256=lrat_digest,
                verified_lrat=bool(checker),seconds=perf_counter()-start)


def exhaustive_parts(terms):
    """Test whether a union of checked split guards covers all assignments."""
    @cache
    def covers(proofs):
        if () in proofs:
            return True
        if not proofs:
            return False
        counts = Counter(abs(x) for p in proofs for x in p)
        pivot = min(counts, key=lambda x:(-counts[x],x))
        return all(covers(tuple(sorted({tuple(x for x in term if x != value)
                                        for term in proofs if -value not in term})))
                   for value in (pivot,-pivot))

    return covers(tuple(sorted(set(terms))))


def unresolved_parts(terms, arcs):
    gaps = []
    for bits in product("01",repeat=len(arcs)):
        fixed = {arc if bit == "1" else -arc for arc,bit in zip(arcs,bits)}
        valid_proofs = [tuple(x for x in term if x not in fixed)
                        for term in terms if all(-x not in fixed for x in term)]
        if not exhaustive_parts(valid_proofs):
            gaps.append("".join(bits))
    return gaps


def audit(args):
    schedule = {case.id:case.cube for case in cases()}
    coverage = {}
    basis = {}
    winners = {}
    split_inventory = {}
    for campaign in (args.campaign,*args.also):
        records = json.loads((campaign/"partition.json").read_text(encoding="utf-8"))
        declared = {r["case"]:r for r in records}
        assert len(declared) == len(records)
        for case,record in declared.items():
            if args.case is not None and case != args.case:
                continue
            provenance = {k:record[k] for k in ("cube","guard_code","total_leaves","leaf_literals")}
            provenance["outside_rotation"] = record.get("outside_rotation",False)
            provenance["guard_reversal"] = record.get("guard_reversal",False)
            if case in basis:
                if provenance != basis[case]:
                    raise ValueError(f"incompatible guard bases for {case}, including {campaign}")
            else:
                coverage[case] = check_guard_inventory(record,schedule[case])
                basis[case] = provenance
            chosen_leaves = record["sample_indices"]
            assert (len(chosen_leaves) == len(set(chosen_leaves))
                    and all(type(i) is int and 0 <= i < len(coverage[case]) for i in chosen_leaves))
            for i,arcs in record.get("splits",{}).items():
                assert i == str(int(i)) and int(i) in chosen_leaves
                cube = fix_guard(schedule[case],coverage[case][int(i)])
                assert arcs and len(arcs) == len(set(arcs))
                assert all(type(a) is int and 1 <= a <= len(EDGES) and cube[a-1] == "?" for a in arcs)
                if len(arcs) >= len(split_inventory.get((case,int(i)),())):
                    split_inventory[case,int(i)] = tuple(arcs)
        with (campaign/"results.jsonl").open(encoding="utf-8") as ledger:
            rows = [json.loads(line) for line in ledger if line.endswith("\n")]
        row_ids = [(r["case"],r["leaf"],r.get("part","")) for r in rows]
        assert len(row_ids) == len(set(row_ids))
        for row in rows:
            case,leaf = row["case"],row["leaf"]
            if args.case is not None and case != args.case:
                continue
            record = declared[case]
            assert leaf in record["sample_indices"]
            choices = row.get("part","")
            arcs = record.get("splits",{}).get(str(leaf),[])
            assert isinstance(choices,str) and len(choices) == len(arcs) and set(choices) <= {"0","1"}
            signed = tuple(sorted((a if b == "1" else -a for a,b in zip(arcs,choices)),key=abs))
            if row["status"] == "verified_unsat" and row.get("support") == 0:
                winners[case,leaf,signed] = campaign,row
    proof_sets = {}
    for case,leaf,signed in winners:
        proof_sets.setdefault((case,leaf),set()).add(signed)
    covered = {key for key,terms in proof_sets.items() if exhaustive_parts(terms)}
    print(json.dumps({"independently_verified_guard_counts":{case:len(leaves) for case,leaves in coverage.items()},
                      "receipt_covered_leaves":{case:sum(root==case for root,_ in covered) for case in coverage}}),flush=True)
    if args.gaps:
        for case,leaves in coverage.items():
            if args.case is not None and case != args.case:
                continue
            gaps = {}
            for leaf in range(len(leaves)):
                if (case,leaf) in covered:
                    continue
                arcs = split_inventory.get((case,leaf),())
                gaps[leaf] = dict(arcs=arcs,parts=unresolved_parts(proof_sets.get((case,leaf),()),arcs))
            print(json.dumps(dict(case=case,receipt_gaps=gaps)),flush=True)
        return
    if args.require_complete:
        selected = {args.case} if args.case is not None else coverage.keys()
        assert selected <= coverage.keys()
        assert all((case,i) in covered for case in selected for i in range(len(coverage[case])))
        relevant = sum(case in selected for case,_,_ in winners)
        if args.leaves is not None or (args.limit is not None and args.limit < relevant):
            raise ValueError("a complete audit requires checking every leaf")
    if args.leaves is not None:
        assert args.case is not None or len(coverage) == 1
        name = args.case or next(iter(coverage))
        needed = set(args.leaves)
        targets = [(*item,signed) for (case,leaf,signed),item in winners.items() if case == name and leaf in needed]
        assert {r["leaf"] for _,r,_ in targets} == needed
    else:
        eligible = [(*item,signed) for (case,_,signed),item in winners.items() if args.case is None or case == args.case]
        targets = eligible[:args.limit or (len(winners) if args.require_complete else 2)]
    assert targets
    tasks = []
    for campaign,row,signed in targets:
        name,leaf = row["case"],row["leaf"]
        cube = fix_guard(schedule[name],coverage[name][leaf])
        cube = fix_guard(cube,signed)
        tasks.append((campaign,row,cube,args.checker,signed))
    if args.workers == 1:
        for task in tasks:
            print(json.dumps(verify_leaf(*task)),flush=True)
    else:
        with ProcessPoolExecutor(max_workers=args.workers) as pool:
            jobs = [pool.submit(verify_leaf,*task) for task in tasks]
            for job in as_completed(jobs):
                print(json.dumps(job.result()),flush=True)


def inventory(args):
    import numpy as np
    timetable = {case.id:case.cube for case in cases()}
    n = len(PATTERN_EDGES)
    weights = np.arange(n,dtype=np.int64)
    weights = np.left_shift(1,weights)
    perm = np.array(tuple(permutations(range(7))),dtype=np.int8)
    sources = perm[:,[a for a,_ in PATTERN_EDGES]]
    targets = perm[:,[b for _,b in PATTERN_EDGES]]
    types = []
    for representative in tournament_types(7):
        matrix = np.array(from_arc_code(7,representative),dtype=np.int8)
        words = matrix[sources,targets] @ weights
        types.append((int(words.min()),words))
    types.sort(key=lambda x:x[0])
    owner = np.full(1 << n,-1,dtype=np.int16)
    for i,(_,words) in enumerate(types):
        assert np.all(owner[words] == -1)
        owner[words] = i
    assert np.all(owner >= 0)

    @cache
    def local_choices(free):
        pieces = np.array([0],dtype=np.int32)
        for pos in range(n):
            if (free >> pos) & 1:
                pieces = np.concatenate((pieces,pieces | (1 << pos)))
        return pieces

    results = []
    for name,cube in timetable.items():
        projection_shapes = Counter()
        for vertices in combinations(range(13),7):
            free,fixed = 0,0
            for i,edge in enumerate(combinations(vertices,2)):
                value = cube[EDGE_ID[edge]-1]
                free |= (value == "?") << i
                fixed |= (value == "1") << i
            projection_shapes[free,fixed] += 1
        masses = np.zeros(456,dtype=np.int64)
        for (free,fixed),multiplicity in projection_shapes.items():
            counts = np.bincount(owner[local_choices(free) | fixed],minlength=456)
            masses += counts * (multiplicity << (n-free.bit_count()))
        pick = int(masses.argmin())
        code = types[pick][0]
        guards = placements_by_injection(cube,code)
        assert guards and () not in guards
        results.append(dict(case=name,free=cube.count("?"),guard_code=code,guard_mass=int(masses[pick]),
                            leaves=len(guards),remaining=sorted(Counter(cube.count("?")-len(g) for g in guards).items())))
    result = dict(cases=results,total_leaves=sum(r["leaves"] for r in results))
    with args.output.open("x",encoding="utf-8") as out:
        print(json.dumps(result,indent=2),file=out)
    print(json.dumps(result),flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(required=True,dest="command")
    audit_args = sub.add_parser("audit")
    audit_args.add_argument("campaign",type=Path)
    audit_args.add_argument("--also",type=Path,nargs="+",default=[])
    audit_args.add_argument("--leaves",type=int,nargs="+")
    audit_args.add_argument("--case")
    audit_args.add_argument("--limit",type=int)
    audit_args.add_argument("--workers",type=int,default=1)
    audit_args.add_argument("--gaps",action="store_true",help="list uncovered split prefixes without reading proof files")
    audit_args.add_argument("--checker",type=Path)
    audit_args.add_argument("--require-complete",action="store_true")
    inventory_args = sub.add_parser("inventory")
    inventory_args.add_argument("output",type=Path)
    args = parser.parse_args()
    if not __debug__:
        raise RuntimeError("run with assertions enabled")
    if args.command == "audit" and (args.workers < 1 or (args.limit is not None and args.limit < 1)):
        parser.error("audit limits must be positive")
    if args.command == "audit" and args.gaps and args.require_complete:
        parser.error("receipt summaries and full content audits are separate modes")
    audit(args) if args.command == "audit" else inventory(args)


if __name__ == "__main__":
    main()
