"""Independently audit r=1 guard coverage, DIMACS semantics, and optionally LRAT."""

import argparse
from collections import defaultdict
from hashlib import sha256
from itertools import combinations, permutations
import json
from pathlib import Path
import subprocess
from time import perf_counter


PATTERN_EDGES = tuple(combinations(range(7),2))
HOST_EDGES = tuple(combinations(range(13),2))


def labelled_words(code):
    directed = [[0]*7 for _ in range(7)]
    for index,(i,j) in enumerate(PATTERN_EDGES):
        direction = (code >> index) & 1
        directed[i][j],directed[j][i] = direction,1-direction
    return {sum(directed[p[i]][p[j]] << k for k,(i,j) in enumerate(PATTERN_EDGES))
            for p in permutations(range(7))}


def regenerate_families(fixed,free,codes):
    owner = {}
    for code in codes:
        assert 0 <= code < 1 << len(PATTERN_EDGES)
        for word in labelled_words(code):
            assert word not in owner
            owner[word] = code
    seen = {code:set() for code in codes}
    nchoices = 0
    for vertices in combinations(range(13),7):
        base,unknown,wide = 0,0,0
        projection = []
        for i,(a,b) in enumerate(combinations(vertices,2)):
            local_bit = 1 << i
            ij = (a,b)
            if ij in fixed:
                if fixed[ij]:
                    base |= local_bit
            else:
                host_bit = free[ij]
                projection.append((local_bit,host_bit))
                unknown |= local_bit
                wide |= host_bit
        word = unknown
        while True:
            nchoices += 1
            code = owner.get(base | word)
            if code is not None:
                up = sum(host_bit for local_bit,host_bit in projection if word & local_bit)
                seen[code].add((up,wide ^ up))
            if not word:
                break
            word = (word - 1) & unknown
    return seen,nchoices


def calculate_guards(fixed, free, families):
    def mul2(i):
        return 2*i % 7 if i < 7 else i

    def negate(i):
        return -i % 7 if i < 7 else (-((i-6)) % 7)+6

    transforms = [(mul2,False),(negate,True)]
    for transform,reversal in transforms:
        for (a,b),bit in fixed.items():
            x,y = transform(a),transform(b)
            assert fixed[min(x,y),max(x,y)] == bit ^ reversal ^ (x > y)
    raw = families[65538] | families[524416]
    assert len(raw) == 468

    def transform_guard(guard, label_map, reversal):
        output = [0,0]
        for (a,b),source in free.items():
            if source & (guard[0] | guard[1]):
                x,y = label_map(a),label_map(b)
                negative = bool(source & guard[1])
                output[negative ^ reversal ^ (x > y)] |= free[min(x,y),max(x,y)]
        return tuple(output)

    missing = set(raw)
    guards = []
    while missing:
        guard = min(missing)
        component = {guard}
        todo = [guard]
        while todo:
            source = todo.pop()
            for transform,reversal in transforms:
                target = transform_guard(source,transform,reversal)
                assert target in raw
                if target not in component:
                    component.add(target)
                    todo.append(target)
        assert component <= missing
        missing.difference_update(component)
        guards.append(guard)
    assert len(guards) == 78
    return guards


def check_cnf(path, branch, families, size):
    p,n = branch["fixed"]
    mask = ~(p | n)
    pattern_iter = iter(branch["patterns"])
    units = []
    group = defaultdict(set)
    next_var = size+1
    with path.open("r",encoding="ascii") as src:
        tag,fmt,nvars,nclauses = src.readline().split()
        assert (tag,fmt) == ("p","cnf")
        assert int(nvars) == branch["variables"] and int(nclauses) == branch["clauses"]
        for _ in range(int(nclauses)):
            record = list(map(int,src.readline().split()))
            assert record and record.pop() == 0 and 0 not in record
            if len(record) == 1 and abs(record[0]) <= size:
                units.append(record[0])
            elif len(record) == 2 and record[0] < -size and abs(record[1]) <= size:
                assert record[1] not in group[-record[0]]
                group[-record[0]].add(record[1])
            else:
                code = next(pattern_iter)
                count = len(record)
                assert record == list(range(next_var,next_var+count))
                assert set(record) == group.keys()
                actual = set()
                for criterion in group.values():
                    pos = sum(1 << (x-1) for x in criterion if x > 0)
                    neg = sum(1 << (-x-1) for x in criterion if x < 0)
                    assert not (pos & neg)
                    actual.add((pos,neg))
                assert len(actual) == count
                expected = {(a & mask,b & mask) for a,b in families[code] if not ((a & n) or (b & p))}
                assert (0,0) not in expected and actual == expected
                next_var += count
                group.clear()
        assert src.read().strip() == ""
    assert not group and next_var == int(nvars)+1
    assert next(pattern_iter,None) is None
    expected_units = [i+1 for i in range(size) if (p >> i) & 1]
    expected_units += [-i-1 for i in range(size) if (n >> i) & 1]
    assert units == expected_units


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("portfolio",type=Path,help="independently generated whole.json")
    parser.add_argument("campaign",type=Path)
    parser.add_argument("--checker",type=Path)
    args = parser.parse_args()
    if not __debug__:
        raise RuntimeError("run with assertions enabled")
    started = perf_counter()
    data = json.loads(args.portfolio.read_text(encoding="utf-8"))
    fixed = {(a,b):value for a,b,value in data["fixed"]}
    exact_fixed = {(a,b):(b-a)%7 in (1,2,4) for a,b in HOST_EDGES if b < 7}
    exact_fixed.update({(a,b):((b if b == 0 else b-6)-(a if a == 0 else a-6))%7 in (1,2,3)
                        for a,b in HOST_EDGES if b >= 7 and (a == 0 or a >= 7)})
    assert fixed == exact_fixed
    host_free = tuple(ij for ij in HOST_EDGES if ij not in exact_fixed)
    assert tuple(map(tuple,data["free"])) == host_free and len(host_free) == 36
    free = {edge:1 << i for i,edge in enumerate(host_free)}
    expected = {f["pattern"]:{tuple(term) for term in f["placements"]} for f in data["families"]}
    families,projections = regenerate_families(fixed,free,expected.keys())
    assert families == expected
    guards = calculate_guards(fixed,free,families)
    summary = json.loads((args.campaign/"summary.json").read_text(encoding="utf-8"))
    rows = summary["rows"]
    assert [r["index"] for r in rows] == list(range(78))
    for branch,guard in zip(rows,guards):
        assert branch["status"] == "lrat_verified"
        assert tuple(branch["fixed"]) == guard
        assert len(branch["patterns"]) == len(set(branch["patterns"])) == 60
        stem = args.campaign/f"r1-{branch['index']:03}"
        cnf,proof = stem.with_suffix(".cnf"),stem.with_suffix(".lrat")
        for obj,key in ((cnf,"cnf"),(proof,"lrat")):
            assert obj.stat().st_size == branch[f"{key}_bytes"]
            assert sha256(obj.read_bytes()).hexdigest() == branch[f"{key}_sha256"]
        check_cnf(cnf,branch,families,len(free))
        if args.checker:
            output = subprocess.run([str(args.checker.resolve()),str(cnf),str(proof)],
                                    timeout=10,check=True,capture_output=True,text=True)
            assert output.stdout.strip() == "s VERIFIED UNSAT"
    print(json.dumps(dict(patterns=len(families),candidate_projections=projections,
                          orbit_guards=len(guards),audited_cnfs=len(rows),reran_lrat=bool(args.checker),
                          cnf_bytes=sum(r["cnf_bytes"] for r in rows),
                          lrat_bytes=sum(r["lrat_bytes"] for r in rows),
                          seconds=perf_counter()-started)))


if __name__ == "__main__":
    main()
