"""Exact tests for induced tournament universality through target order seven."""

import argparse
from array import array
from collections import Counter
from functools import cache
from itertools import combinations, groupby, permutations, product
import json
from math import comb, isqrt
from pathlib import Path


KNOWN_TYPE_COUNTS = (0, 1, 1, 2, 4, 12, 56, 456)


@cache
def arc_positions(order):
    return tuple(combinations(range(order), 2))


def validate_tournament(rows):
    rows = tuple(tuple(row) for row in rows)
    order = len(rows)
    if not order or any(len(row) != order for row in rows):
        raise ValueError("expected a nonempty square adjacency matrix")
    for i, row in enumerate(rows):
        if any(type(value) not in (int, bool) or value not in (0, 1) for value in row):
            raise ValueError("adjacency entries must be binary integers")
        if row[i]:
            raise ValueError(f"diagonal entry ({i}, {i}) must be zero")
    for i, j in arc_positions(order):
        if rows[i][j] + rows[j][i] != 1:
            raise ValueError(f"pair ({i}, {j}) must have exactly one directed arc")
    return rows


def from_arc_code(order, code):
    """Decode an integer whose bit j specifies the j-th lexicographic pair i<j."""
    if type(order) is not int or order < 1 or type(code) is not int or not 0 <= code < 1 << comb(order, 2):
        raise ValueError("invalid order or arc code")
    rows = [[0] * order for _ in range(order)]
    for bit, (i, j) in enumerate(arc_positions(order)):
        rows[i][j] = (code >> bit) & 1
        rows[j][i] = 1 - rows[i][j]
    return tuple(map(tuple, rows))


def parse_tournament(text):
    """Read a matrix or a one-line arc bitstring with its first pair first."""
    lines = tuple("".join(line.split("#", 1)[0].split()) for line in text.splitlines())
    lines = tuple(line for line in lines if line)
    if not lines or any(set(line) - {"0", "1"} for line in lines):
        raise ValueError("expected binary orientation data")
    if len(lines) > 1:
        return validate_tournament(tuple(tuple(map(int, line)) for line in lines))
    bits = lines[0]
    root = isqrt(1 + 8 * len(bits))
    order = (root + 1) // 2
    if comb(order, 2) != len(bits):
        raise ValueError("arc bitstring length must be a positive triangular number")
    return from_arc_code(order, int(bits[::-1], 2))


def read_tournament(path):
    return parse_tournament(Path(path).read_text(encoding="utf-8-sig"))


def _row_masks(rows):
    return tuple(sum(value << j for j, value in enumerate(row)) for row in rows)


def _encode(masks, ordering, pairs):
    code = 0
    for bit, (i, j) in enumerate(pairs):
        code |= ((masks[ordering[i]] >> ordering[j]) & 1) << bit
    return code


def _canonical_masks(masks):
    order = len(masks)
    degrees = tuple(mask.bit_count() for mask in masks)
    vertices = sorted(range(order), key=degrees.__getitem__)
    blocks = tuple(tuple(group) for _, group in groupby(vertices, key=degrees.__getitem__))
    pairs = arc_positions(order)
    # An isomorphism maps each outdegree block to the corresponding block.
    return min(
        _encode(masks, tuple(vertex for block in blocks_in_order for vertex in block), pairs)
        for blocks_in_order in product(*(permutations(block) for block in blocks))
    )


def canonical_code(rows):
    """Order outdegree blocks increasingly, then minimize the integer arc code."""
    return _canonical_masks(_row_masks(validate_tournament(rows)))


@cache
def tournament_types(order):
    """Return all canonical codes in ascending order."""
    if order == 1:
        return (0,)
    if not 2 <= order <= 7:
        raise ValueError("the target order must be between one and seven")
    result = set()
    for old_code in tournament_types(order - 1):
        old = _row_masks(from_arc_code(order - 1, old_code))
        # Deleting a vertex leaves a smaller tournament. Relabel it as its
        # representative and enumerate every possible neighborhood of the new vertex.
        for new_row in range(1 << (order - 1)):
            extended = tuple(
                row | (1 ^ ((new_row >> i) & 1)) << (order - 1)
                for i, row in enumerate(old)
            ) + (new_row,)
            result.add(_canonical_masks(extended))
    return tuple(sorted(result))


def audit_labelled_types(order):
    """Expand every representative by all relabelings and check the entire labelled space."""
    types = tournament_types(order)
    labelled = array("H", [0]) * (1 << comb(order, 2))
    pairs = arc_positions(order)
    count = 0
    for index, representative in enumerate(types, start=1):
        masks = _row_masks(from_arc_code(order, representative))
        for permutation in permutations(range(order)):
            code = _encode(masks, permutation, pairs)
            owner = labelled[code]
            if owner == 0:
                labelled[code] = index
                count += 1
            elif owner != index:
                raise ValueError("two canonical types share a labelled tournament")
    if count != len(labelled):
        raise ValueError("canonical types do not exhaust the labelled space")
    return count


def _coverage(masks, target_order):
    for vertices in combinations(range(len(masks)), target_order):
        induced = tuple(
            sum(((masks[i] >> j) & 1) << label for label, j in enumerate(vertices))
            for i in vertices
        )
        yield vertices, _canonical_masks(induced)


def coverage_counts(rows, target_order=7):
    """Count induced subsets of each canonical type."""
    tournament_types(target_order)
    masks = _row_masks(validate_tournament(rows))
    if len(masks) < target_order:
        raise ValueError("target order exceeds the tournament order")
    return Counter(code for _, code in _coverage(masks, target_order))


def check_tournament(rows, target_order=7, delete_vertices=False):
    """Return exact indexed coverage and, optionally, single-vertex deletion scores."""
    types = tournament_types(target_order)
    masks = _row_masks(validate_tournament(rows))
    order = len(masks)
    if order < target_order:
        raise ValueError("target order exceeds the tournament order")
    frequencies = Counter()
    by_vertex = [Counter() for _ in masks] if delete_vertices else []
    for vertices, code in _coverage(masks, target_order):
        frequencies[code] += 1
        if delete_vertices:
            for vertex in vertices:
                by_vertex[vertex][code] += 1
    if len(types) != KNOWN_TYPE_COUNTS[target_order] or not frequencies.keys() <= set(types):
        raise ValueError("canonical type enumeration failed an independent count check")
    missing = sorted(set(types) - frequencies.keys())
    report = {
        "order": order,
        "target_order": target_order,
        "subsets_checked": sum(frequencies.values()),
        "covered_types": len(frequencies),
        "total_types": len(types),
        "is_universal": not missing,
        "score_sequence": sorted(mask.bit_count() for mask in masks),
        "missing_type_codes": missing,
    }
    if delete_vertices:
        report["covered_types_after_deletion"] = [
            sum(frequencies[code] > removed[code] for code in frequencies) for removed in by_vertex
        ]
    return report


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    source = parser.add_mutually_exclusive_group(required=True)
    source.add_argument("input", nargs="?", type=Path)
    source.add_argument("--bits", help="arc orientations in lexicographic pair order")
    parser.add_argument("--target-order", type=int, choices=range(1, 8), default=7)
    parser.add_argument("--delete-vertices", action="store_true")
    parser.add_argument("--audit-types", action="store_true", help="also verify every labelled target")
    parser.add_argument("--require-universal", action="store_true")
    args = parser.parse_args()
    try:
        rows = read_tournament(args.input) if args.input is not None else parse_tournament(args.bits)
        result = check_tournament(rows, args.target_order, args.delete_vertices)
        if args.audit_types:
            result["labelled_types_audited"] = audit_labelled_types(args.target_order)
    except (ValueError, OSError) as error:
        parser.error(str(error))
    print(json.dumps(result))
    if args.require_universal and not result["is_universal"]:
        raise SystemExit(1)


if __name__ == "__main__":
    main()
