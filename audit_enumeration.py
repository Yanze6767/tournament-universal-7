"""Audit tournament type data and the coverage of exhaustive search ledgers."""

from array import array
import argparse
from collections import Counter, defaultdict
from itertools import permutations
import json
from pathlib import Path
import sys

from check_tournament import (
    _encode, _row_masks, arc_positions, canonical_code, coverage_counts,
    from_arc_code, parse_tournament, tournament_types,
)
from regular_anchors import regular_schedule


ROOT = Path(__file__).resolve().parent


def load_types(audit_labels):
    representatives = [from_arc_code(7, int(x)) for x in
                       (ROOT / "local_representatives.txt").read_text().split()]
    canonical = [canonical_code(graph) for graph in representatives]
    assert len(canonical) == len(set(canonical)) == 456
    assert set(canonical) == set(tournament_types(7))
    source_free = {i for i, graph in enumerate(representatives) if all(sum(row) < 6 for row in graph)}
    assert len(source_free) == 400
    if audit_labels:
        table = array("H")
        with (ROOT / "local_catalog.bin").open("rb") as file:
            table.fromfile(file, 1 << 21)
            assert not file.read(1)
        if sys.byteorder != "little":
            table.byteswap()
        permutations_of_vertices = list(permutations(range(7)))
        for identity, graph in enumerate(representatives):
            masks = _row_masks(graph)
            for perm in permutations_of_vertices:
                assert table[_encode(masks, perm, arc_positions(7))] == identity
        assert sum(Counter(table).values()) == 1 << 21
    return canonical, source_free


def load_ledgers(paths):
    groups = defaultdict(list)
    for path in paths:
        for line in path.read_text().splitlines():
            row = json.loads(line)
            if row["status"] == "found":
                raise ValueError(f"{path} contains a candidate requiring validation")
            groups[row["anchor"]].append(row)
    return groups


def audit_host(row, cube, canonical, required):
    if not row["checked"]:
        assert row["best"] == 0
        return
    assert all(a == "?" or a == b for a, b in zip(cube, row["bits"], strict=True))
    types = set(coverage_counts(parse_tournament(row["bits"])))
    assert len(types & required) == row["best"]
    assert all(canonical[i] in types for i in row.get("filters", row["rare"]))


def audit_source(paths, canonical, source_free):
    groups = load_ledgers(paths)
    schedule = dict(regular_schedule(12, False))
    assert len(schedule) == 14
    required = {canonical[i] for i in source_free}
    assert set(groups) == set(schedule)
    results = []
    for name, cube in schedule.items():
        row, = groups[name]
        assert row["status"] == "closed" and row["free"] == cube.count("?")
        assert row["required"] == 400 and row["best"] < 400
        assert set(row.get("filters", row["rare"])) <= source_free
        audit_host(row, cube, canonical, required)
        results.append(row)
    return {"mode": "source-free", "templates": len(results),
            "checked": sum(row["checked"] for row in results),
            "best": max(row["best"] for row in results)}


def audit_main(paths, canonical):
    required = set(canonical)
    groups = load_ledgers(paths)
    schedule = dict(regular_schedule(13, True))
    reduced = dict(regular_schedule(13, True, True))
    outside = dict(regular_schedule(13, True, True, True))
    outside_only = dict(regular_schedule(13, True, False, True))
    assert len(schedule) == 11
    assert groups.keys() <= (schedule.keys() | outside.keys())
    results = []
    for name, group in sorted(groups.items()):
        rows = [r for r in group if r["status"] in {"closed", "shards_closed"}]
        if not rows:
            continue
        free, = {row["free"] for row in rows}
        candidates = {plans[name] for plans in (schedule, reduced, outside, outside_only)
                      if name in plans and free == plans[name].count("?")}
        claimed = {row["cube"] for row in rows if "cube" in row}
        if claimed:
            assert len(claimed) == 1 and claimed <= candidates
            candidates = claimed
        cube, = candidates
        width, = {row["sieve"][0] for row in rows}
        total_shards = 1 << (free - width)
        intervals = []
        for row in rows:
            _, start, limit, filters = row["sieve"]
            assert row["first_shard"] == start and row["shards_done"] == limit
            assert row["required"] == 456 and row["best"] < 456
            assert len(row["filters"]) == len(set(row["filters"])) == filters
            assert row.get("cube", cube) == cube
            assert 0 <= start < start+limit <= total_shards
            intervals.append((start,start+limit))
        end = covered = 0
        for a, b in sorted(intervals):
            assert a >= end, f"duplicate or overlapping shard ranges for {name}"
            end = b
            covered += b-a
        best = max(rows, key=lambda r:r["best"])
        audit_host(best, cube, canonical, required)
        results.append({"anchor": name, "free": free, "closed_shards": covered,
                        "total_shards": total_shards, "best": best["best"],
                        "checked": sum(row["checked"] for row in rows)})
    full = {row["anchor"] for row in results if row["closed_shards"] == row["total_shards"]}
    groups_of_outside = {name: {a for a in outside if a.startswith(name+"-")} for name in schedule}
    complete = sorted(name for name in schedule if name in full or
                      (groups_of_outside[name] and groups_of_outside[name] <= full))
    return {"mode": "all", "closed_templates": len(complete), "templates": len(schedule),
            "closed_template_ids": complete,
            "checked": sum(row["checked"] for row in results), "coverage": results}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source-free", action="store_true")
    parser.add_argument("--labels", action="store_true")
    parser.add_argument("--require-complete", action="store_true")
    parser.add_argument("ledgers", type=Path, nargs="+")
    args = parser.parse_args()
    canonical, source_free = load_types(args.labels)
    report = (audit_source(args.ledgers, canonical, source_free) if args.source_free
              else audit_main(args.ledgers, canonical))
    if args.labels:
        report["audited_label_count"] = 1 << 21
    print(json.dumps(report, indent=2))
    if args.require_complete and not args.source_free and report["closed_templates"] != report["templates"]:
        raise SystemExit(1)


if __name__ == "__main__":
    main()
