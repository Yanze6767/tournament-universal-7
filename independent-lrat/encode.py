"""DIMACS from mandatory seven-vertex patterns, without search artifacts."""

import argparse
from array import array
from functools import cache
from itertools import combinations, permutations
import json
from pathlib import Path
from time import monotonic


TARGET = 7
ARC_PAIRS = tuple(combinations(range(TARGET), 2))
WORDS = 1 << len(ARC_PAIRS)
UNKNOWN_TYPE = (1 << 16) - 1


@cache
def seven_types():
    """Mark the orbits of all unlabelled types under explicit relabelings."""
    positions = {pair: i for i, pair in enumerate(ARC_PAIRS)}
    actions = []
    for p in permutations(range(TARGET)):
        reverse = 0
        images = [0] * len(ARC_PAIRS)
        for k, (u, v) in enumerate(ARC_PAIRS):
            a, b = p[u], p[v]
            reverse |= (a > b) << k
            images[positions[min(a,b),max(a,b)]] = 1 << k
        # A word is assembled from three independent seven-bit chunks.
        tables = []
        for off in (0, 7, 14):
            tab = [0]
            for bit in images[off:off+7]:
                tab += [x | bit for x in tab]
            tables.append(tab)
        actions.append((reverse, *tables))
    owners = array("H", [UNKNOWN_TYPE]) * WORDS
    representatives = []
    for word in range(WORDS):
        if owners[word] != UNKNOWN_TYPE:
            continue
        identity = len(representatives)
        representatives.append(word)
        a, b, c = word & 127, (word >> 7) & 127, word >> 14
        for reverse, first, second, third in actions:
            label = reverse ^ first[a] ^ second[b] ^ third[c]
            if owners[label] not in (UNKNOWN_TYPE, identity):
                raise AssertionError("two distinct pattern orbits intersect")
            owners[label] = identity
    assert len(representatives) == 456 and UNKNOWN_TYPE not in owners
    return owners, representatives


class Formula:
    def __init__(self, variables):
        self.variables = variables
        self.clauses = []

    def new(self):
        self.variables += 1
        return self.variables

    def add(self, clause):
        self.clauses.append(tuple(clause))
        return len(self.clauses)

    def write(self, filename):
        with filename.open("w", encoding="ascii", newline="\n") as f:
            f.write(f"p cnf {self.variables} {len(self.clauses)}\n")
            for clause in self.clauses:
                f.write(" ".join(map(str, clause)) + " 0\n")


class Problem:
    def __init__(self, order, cube):
        self.order = order
        self.edges = tuple(combinations(range(order),2))
        assert len(cube) == len(self.edges) and set(cube) <= set("01?")
        self.cube = cube
        edge_id = {edge: i+1 for i, edge in enumerate(self.edges)}
        self.subsets = []
        for vertices in combinations(range(order),TARGET):
            variables = [edge_id[e] for e in combinations(vertices,2)]
            fixed = sum((cube[lit-1] == "1") << p for p,lit in enumerate(variables))
            free = tuple((1 << p,lit) for p,lit in enumerate(variables) if cube[lit-1] == "?")
            self.subsets.append((fixed,free,tuple(variables)))

    def rank(self, owners):
        masses = [0] * 456
        for fixed, free, _ in self.subsets:
            free_mask = sum(bit for bit,_ in free)
            weight = 1 << (21-len(free))
            choice = free_mask
            while True:
                masses[owners[fixed | choice]] += weight
                if not choice:
                    break
                choice = (choice - 1) & free_mask
        return sorted(range(len(masses)), key=lambda p: (masses[p],p)), masses

    def placements(self, owners, required):
        families = {i: set() for i in required}
        for fixed, free, _ in self.subsets:
            free_mask = sum(bit for bit,_ in free)
            choice = free_mask
            while True:
                type_id = owners[fixed | choice]
                if type_id in required:
                    families[type_id].add(tuple(var if bit & choice else -var for bit,var in free))
                if not choice:
                    break
                choice = (choice-1) & free_mask
        return {i: sorted(family) for i,family in families.items()}

    def present(self, owners, bits):
        return {owners[sum(bits[var-1] << i for i,var in enumerate(variables))]
                for _,_,variables in self.subsets}

    def formula(self):
        cnf = Formula(len(self.edges))
        for index, direction in enumerate(self.cube, 1):
            if direction != "?":
                cnf.add((index if direction == "1" else -index,))
        return cnf


def add_dnf(cnf, placements, backward=False, cache=None):
    """Enforce existence of a placement; return the clause IDs for RUP cuts."""
    if () in placements:
        return None
    terms = []
    heads = []
    for literals in placements:
        if cache is not None and literals in cache:
            selector, hints = cache[literals]
        else:
            selector = cnf.new()
            hints = tuple((lit,cnf.add((-selector,lit))) for lit in literals)
            if backward:
                cnf.add((selector,*(-literal for literal in literals)))
            if cache is not None:
                cache[literals] = selector,hints
        terms.append(hints)
        heads.append(selector)
    return cnf.add(heads), terms


def example():
    """An order-13 amalgam of the two regular anchors with one common label."""
    paley = {1,2,4}
    carousel = {1,2,3}
    first = tuple(range(7))
    second = (0,*range(7,13))
    pin = {}
    for order,differences in ((first,paley),(second,carousel)):
        for i,j in ARC_PAIRS:
            pin[order[i],order[j]] = "1" if (j-i)%7 in differences else "0"
    return "".join(pin.get(e,"?") for e in combinations(range(13),2))


def main():
    p = argparse.ArgumentParser(description=__doc__)
    cases = p.add_mutually_exclusive_group()
    cases.add_argument("--cube")
    cases.add_argument("--case")
    p.add_argument("--order", type=int, default=13)
    p.add_argument("--patterns", type=int, default=20)
    p.add_argument("--ids", type=int, nargs="+")
    p.add_argument("--iff", action="store_true")
    p.add_argument("--output", type=Path, required=True)
    args = p.parse_args()
    started = monotonic()
    if args.case:
        from sat_cases import cases as make_cases
        schedule = {case.id:case.cube for case in make_cases(args.order)}
        cube = schedule[args.case]
    else:
        cube = args.cube or example()
    problem = Problem(args.order, cube)
    owners, reps = seven_types()
    ranked, masses = problem.rank(owners)
    indices = args.ids or ranked[:args.patterns]
    assert indices and len(set(indices)) == len(indices) and all(0 <= i < 456 for i in indices)
    families = problem.placements(owners, set(indices))
    formula = problem.formula()
    selectors = {}
    for type_id in indices:
        add_dnf(formula, families[type_id], backward=args.iff, cache=selectors)
    formula.write(args.output)
    print(json.dumps({"free": cube.count("?"), "cube": cube, "variables": formula.variables,
                      "clauses": len(formula.clauses), "pattern_ids": indices,
                      "pattern_codes": [reps[i] for i in indices],
                      "placements": [len(families[i]) for i in indices],
                      "mass": [masses[i] for i in indices], "seconds": monotonic()-started}))


if __name__ == "__main__":
    main()
