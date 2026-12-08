"""Independently derive the finite anchor cases from the two arc definitions."""

import argparse
from collections import defaultdict
from dataclasses import asdict, dataclass
from functools import cache
from itertools import combinations, permutations, product
import json


SEVEN = tuple(range(7))
PALEY = frozenset({1, 2, 4})
CAROUSEL = frozenset({1, 2, 3})


def relation(differences, start, end):
    return (end - start) % 7 in differences


def restriction(differences, vertices):
    return tuple(relation(differences, u, v) for u, v in combinations(vertices, 2))


@cache
def maps_of_anchor(differences, reverse=False):
    """Find every automorphism, or every isomorphism to the reverse anchor."""
    desired = tuple(bit ^ reverse for bit in restriction(differences, SEVEN))
    return tuple(images for images in permutations(SEVEN)
                 if restriction(differences, images) == desired)


@cache
def raw_overlap_maps(size):
    """Match all induced orders of the carousel to each indexed Paley subset."""
    words = defaultdict(list)
    for carousel_subset in permutations(SEVEN, size):
        words[restriction(CAROUSEL, carousel_subset)].append(carousel_subset)
    return frozenset(
        tuple(zip(paley_subset, carousel_subset))
        for paley_subset in combinations(SEVEN, size)
        for carousel_subset in words[restriction(PALEY, paley_subset)]
    )


def move_overlap(overlap, paley_map, carousel_map):
    return tuple(sorted((paley_map[u], carousel_map[v]) for u, v in overlap))


@cache
def paired_maps(allow_reverse):
    return tuple(
        (p, c, reverse)
        for reverse in range(1 + allow_reverse)
        for p in maps_of_anchor(PALEY, bool(reverse))
        for c in maps_of_anchor(CAROUSEL, bool(reverse))
    )


@cache
def overlap_orbits(size, allow_reverse):
    raw = raw_overlap_maps(size)
    unseen = set(raw)
    paired = paired_maps(allow_reverse)
    representatives = []
    while unseen:
        representative = min(unseen)
        images = frozenset(move_overlap(representative, p, c) for p, c, _ in paired)
        if not images <= unseen:
            raise AssertionError("overlap orbits are not a partition")
        unseen.difference_update(images)
        representatives.append(representative)
    return tuple(representatives)


def embed_anchors(overlap):
    carousel = dict((c, p) for p, c in overlap)
    unused = tuple(c for c in SEVEN if c not in carousel)
    carousel.update(zip(unused, range(7, 7 + len(unused)), strict=True))
    return SEVEN, tuple(carousel[c] for c in SEVEN)


def anchor_edges(labels, differences):
    return {(labels[u], labels[v]) for u in SEVEN for v in SEVEN
            if relation(differences, u, v)}


def joined_permutation(order, before, after, p, c):
    before_p, before_c = before
    after_p, after_c = after
    mapping = {v: v for v in range(len(set(before_p) | set(before_c)), order)}
    for before_anchor, after_anchor, permutation in ((before_p, after_p, p), (before_c, after_c, c)):
        for old, new in zip(before_anchor, (after_anchor[i] for i in permutation), strict=True):
            if old in mapping and mapping[old] != new:
                raise AssertionError("inconsistent anchor maps")
            mapping[old] = new
    image = tuple(mapping[i] for i in range(order))
    if set(image) != set(range(order)):
        raise AssertionError("joined anchor maps are not a permutation")
    return image


def move_edges(edges, relative_labels, reverse):
    if reverse:
        return {(relative_labels[v], relative_labels[u]) for u, v in edges}
    return {(relative_labels[u], relative_labels[v]) for u, v in edges}


def canon_pivot(order, overlap, paley, carousel, edges):
    """Find a reversal stabilizer that flips one free arc in the anchor union."""
    union = set(paley) | set(carousel)
    candidate = []
    for p, c, reverse in paired_maps(True):
        if not reverse or move_overlap(overlap, p, c) != overlap:
            continue
        image = joined_permutation(order, (paley, carousel), (paley, carousel), p, c)
        if move_edges(edges, image, reverse) != edges:
            raise AssertionError("relabeled reversal changes the anchor constraints")
        fixed_points = sorted(v for v in union if image[v] == v)
        for u, v in combinations(fixed_points, 2):
            if (u, v) not in edges and (v, u) not in edges:
                candidate.append(((u, v), image))
    return min(candidate) if candidate else (None, None)


def outside_normal_forms(outside):
    forward = tuple(combinations(outside, 2))
    if len(outside) < 2:
        yield "", (), None
        return
    yield "-t", forward, None
    if len(outside) == 3:
        u, v, w = outside
        cycle = ((u, v), (v, w), (w, u))
        for trace in ("000", "001", "011", "111"):
            yield "-c" + trace, cycle, trace


def outside_edges(the_form, outside):
    _, internal, trace = the_form
    cross = () if trace is None else tuple(
        (0, v) if b == "1" else (v, 0) for v, b in zip(outside, trace, strict=True)
    )
    return set(internal) | set(cross)


def audit_outside(outside):
    """Check every local orientation and trace against all outsider relabelings."""
    internal = tuple(combinations(outside, 2))
    cross = tuple((0, v) for v in outside)
    forms = tuple(outside_edges(form, outside) for form in outside_normal_forms(outside))
    for configuration in product((False, True), repeat=len(internal) + len(cross)):
        edges = [pair if forward else pair[::-1]
                 for pair, forward in zip(internal + cross, configuration, strict=True)]
        reachable = set()
        for perm in permutations(outside):
            move = dict(zip(outside, perm, strict=True))
            move[0] = 0
            mapped = {(move[u], move[v]) for u, v in edges}
            reachable.update(i for i, fixed in enumerate(forms) if fixed <= mapped)
        if len(reachable) != 1:
            raise AssertionError("outside orbit has a missing or ambiguous normal form")


@dataclass(frozen=True)
class Case:
    id: str
    overlap: int
    cube: str
    overlap_map: tuple[tuple[int, int], ...]
    paley: tuple[int, ...]
    carousel: tuple[int, ...]
    fixed_arcs: tuple[tuple[int, int], ...]
    pivot: tuple[int, int] | None
    reversing_permutation: tuple[int, ...] | None
    outside: tuple[int, ...]
    outside_trace: str | None


@cache
def cases(order=13, normalized=True, allow_reverse=True):
    """Return an exhaustive cover of hosts containing both mandatory anchors."""
    if order not in (12, 13):
        raise ValueError("the proof schedule supports orders 12 and 13")
    output = []
    for size in range(14 - order, 8):
        overlaps = overlap_orbits(size, allow_reverse)
        for offset, mapping in enumerate(overlaps, 1):
            p, c = embed_anchors(mapping)
            base = anchor_edges(p, PALEY) | anchor_edges(c, CAROUSEL)
            outside = tuple(v for v in range(order) if v not in set(p) | set(c))
            pivot, witness = (canon_pivot(order, mapping, p, c, base)
                              if normalized and allow_reverse else (None, None))
            choices = tuple(outside_normal_forms(outside)) if normalized else (("", (), None),)
            for name, internal, trace in choices:
                extra = outside_edges((name, internal, trace), outside)
                fixed = base | extra | ({pivot} if pivot is not None else set())
                if any((v, u) in fixed for u, v in fixed):
                    raise AssertionError("conflicting fixed arcs")
                cube = "".join("1" if (u, v) in fixed else "0" if (v, u) in fixed else "?"
                               for u, v in combinations(range(order), 2))
                output.append(Case(f"p{size}-{offset:02}{name}", size, cube, mapping, p, c,
                                   tuple(sorted(fixed)), pivot, witness, outside, trace))
    return tuple(output)


def all_compatible_partial_injections():
    """Second enumeration, matching images one vertex and one arc at a time."""
    def visit(left, used, pairs):
        if left == 7:
            yield pairs
            return
        yield from visit(left + 1, used, pairs)
        for right in SEVEN:
            if right not in used and all(relation(PALEY, a, left) == relation(CAROUSEL, b, right)
                                         for a, b in pairs):
                yield from visit(left + 1, used | {right}, pairs + ((left, right),))

    return tuple(visit(0, set(), ()))


def audit_joined_hosts():
    """Check that a witnessed global permutation covers every raw anchor joining."""
    indexed = defaultdict(set)
    for injection in all_compatible_partial_injections():
        indexed[len(injection)].add(injection)
    for size in range(1, 8):
        if indexed[size] != raw_overlap_maps(size):
            raise AssertionError("two enumerations disagree about compatible overlap injections")
    checked = set()
    for size in range(1, 5):
        for representative in overlap_orbits(size, True):
            before = embed_anchors(representative)
            edges = anchor_edges(before[0], PALEY) | anchor_edges(before[1], CAROUSEL)
            for p, c, reverse in paired_maps(True):
                overlap = move_overlap(representative, p, c)
                if overlap in checked:
                    continue
                after = embed_anchors(overlap)
                relabeling = joined_permutation(13, before, after, p, c)
                mapped = move_edges(edges, relabeling, reverse)
                needed = anchor_edges(after[0], PALEY) | anchor_edges(after[1], CAROUSEL)
                if mapped != needed:
                    raise AssertionError("a representative failed to cover a joined host template")
                checked.add(overlap)
    if checked != set().union(*(indexed[size] for size in range(1, 8))):
        raise AssertionError("a raw joining has no relabeling witness")
    return len(checked)


def audit():
    """Independently count and audit all raw overlap injections and normal forms."""
    if tuple(len(maps_of_anchor(anchor, reverse)) for anchor in (PALEY, CAROUSEL)
             for reverse in (False, True)) != (21, 21, 7, 7):
        raise AssertionError("unexpected anchor symmetry groups")
    raw = tuple(len(raw_overlap_maps(size)) for size in range(1, 8))
    only_relabel = tuple(len(overlap_orbits(size, False)) for size in range(1, 8))
    with_reversal = tuple(len(overlap_orbits(size, True)) for size in range(1, 8))
    if only_relabel != (1, 3, 7, 4, 0, 0, 0) or with_reversal != (1, 3, 4, 3, 0, 0, 0):
        raise AssertionError("unexpected overlap orbit counts")
    for size in range(4):
        audit_outside(tuple(range(10, 10 + size)))
    plan = cases()
    if len(plan) != 23:
        raise AssertionError("unexpected number of normalized cases")
    return {"raw_overlap_maps": raw, "relabel_only": only_relabel,
            "relabel_and_reverse": with_reversal, "raw_joins_with_checked_host_permutation": audit_joined_hosts(),
            "normalized_order_13_cases": len(plan)}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--order", type=int, default=13, choices=(12, 13))
    parser.add_argument("--raw", action="store_true", help="omit optional normalizations")
    parser.add_argument("--no-reverse", action="store_true", help="omit arc reversal")
    parser.add_argument("--audit", action="store_true", help="verify full coverage of case orbits")
    args = parser.parse_args()
    output = (audit() if args.audit else
              [asdict(case) for case in cases(args.order, not args.raw, not args.no_reverse)])
    print(json.dumps(output, indent=2))


if __name__ == "__main__":
    main()
