"""Independent small-cube and production-receipt audit of the r=4 tournament reduction."""

import argparse
from array import array
from collections import Counter, defaultdict
from hashlib import sha256
from itertools import combinations, permutations, product
import json
import os
from pathlib import Path
import subprocess
import tempfile
import time

from regular_anchors import regular_schedule


EDGES = tuple(combinations(range(13), 2))
POSITION = {edge: k for k, edge in enumerate(EDGES)}
SUBSETS = tuple(tuple(POSITION[edge] for edge in combinations(vertices, 2))
                for vertices in combinations(range(13), 7))
LEDGERS = ("main_overlap1_sieve.jsonl", "main_overlap2_sieve.jsonl", "main_overlap3_sieve.jsonl",
           "main_overlap3_retry.jsonl", "main_overlap4_reduced.jsonl")


def orientations(path):
    return [json.loads(line) for line in path.read_text(encoding="utf-8").splitlines()]


def literal_coverage(bits, labels):
    orientations = tuple(map(int, bits))
    return Counter(labels[sum(orientations[e] << i for i, e in enumerate(subset))] for subset in SUBSETS)


def normalized_orbits(plan):
    outside = (10, 11, 12)
    local_edges = ((0, 10), (0, 11), (0, 12), (10, 11), (10, 12), (11, 12))
    locations = tuple(POSITION[e] for e in local_edges)
    families = {stem: [tuple(cube[i] for i in locations) for name, cube in plan.items() if name.startswith(stem+"-")]
                for stem in ("reg-4-08", "reg-4-09", "reg-4-10")}
    for patterns in families.values():
        assert len(patterns) == 5
        for word in product("01", repeat=6):
            direction = dict(zip(local_edges, word, strict=True))
            matched = set()
            for images in permutations(outside):
                order = dict(zip(outside, images, strict=True)) | {0: 0}
                relabeled = []
                for i, j in local_edges:
                    u, v = order[i], order[j]
                    value = direction[min(u, v), max(u, v)]
                    relabeled.append(value if u < v else str(1-int(value)))
                for k, pattern in enumerate(patterns):
                    if all(expected == "?" or expected == actual for expected, actual in zip(pattern, relabeled)):
                        matched.add(k)
            assert len(matched) == 1
    return 64 * len(families)


def production_receipts(root, labels, schedules, target):
    intervals = defaultdict(list)
    per_anchor = defaultdict(Counter)
    checked_rows = 0
    unclosed_rows = 0
    for name in LEDGERS:
        for row in orientations(root / name):
            if row["status"] not in {"closed", "shards_closed"}:
                unclosed_rows += 1
                continue
            anchor = row["anchor"]
            width, start, length, filters = row["sieve"]
            choices = {plan[anchor] for plan in schedules if anchor in plan and plan[anchor].count("?") == row["free"]}
            if "cube" in row:
                assert row["cube"] in choices
                cube = row["cube"]
            else:
                cube, = choices
            high_shards = 1 << (cube.count("?") - width)
            assert 0 <= start < start + length <= high_shards
            assert (row["first_shard"], row["shards_done"]) == (start, length)
            assert len(set(row["filters"])) == len(row["filters"]) == filters
            assert row["required"] == 456 and 0 <= row["best"] < 456 and row["checked"] >= 0
            assert all(expected == "?" or expected == bit for expected, bit in zip(cube, row["bits"], strict=True))
            free_index = int("".join(bit for expected, bit in zip(cube, row["bits"], strict=True) if expected == "?")[::-1], 2)
            if row["checked"]:
                assert start <= free_index >> width < start + length
                occupied = literal_coverage(row["bits"], labels)
                assert set(row["filters"]) <= set(occupied) and len(occupied) == row["best"]
            else:
                assert free_index == row["best"] == 0
            intervals[anchor, cube, width].append((start, start + length))
            per_anchor[anchor]["checked"] += row["checked"]
            per_anchor[anchor]["best"] = max(per_anchor[anchor]["best"], row["best"])
            checked_rows += 1
    assert {anchor for anchor, _, _ in intervals} == {row["anchor"] for row in target["coverage"]}
    assert len(intervals) == len(target["coverage"])
    for (anchor, cube, width), windows in intervals.items():
        match, = [row for row in target["coverage"] if row["anchor"] == anchor]
        cursor = 0
        for start, end in sorted(windows):
            assert start == cursor
            cursor = end
        assert cursor == 1 << (cube.count("?") - width) == match["closed_shards"] == match["total_shards"]
        assert per_anchor[anchor]["checked"] == match["checked"] and per_anchor[anchor]["best"] == match["best"]
    assert sum(x["checked"] for x in per_anchor.values()) == target["checked"]
    return {"closed_rows": checked_rows, "excluded_unfinished_rows": unclosed_rows,
            "complete_exact_cubes": len(intervals), "scored_candidates": target["checked"]}


def literal_cube(cube, labels, required):
    free = {arc: j for j, arc in enumerate(i for i, bit in enumerate(cube) if bit == "?")}
    forms = []
    affected = [[] for _ in free]
    for subset in SUBSETS:
        code = 0
        for position, arc in enumerate(subset):
            if arc in free:
                affected[free[arc]].append((len(forms), 1 << position))
            elif cube[arc] == "1":
                code |= 1 << position
        forms.append(code)
    counts = Counter(labels[code] for code in forms)
    survivors = set()
    best = 0
    for i in range(1 << len(free)):
        if i:
            bit = (i & -i).bit_length() - 1
            for index, bit_mask in affected[bit]:
                before = labels[forms[index]]
                forms[index] ^= bit_mask
                after = labels[forms[index]]
                if after != before:
                    counts[before] -= 1
                    if not counts[before]:
                        del counts[before]
                    counts[after] += 1
        if required <= counts.keys():
            survivors.add(i ^ (i >> 1))
            best = max(best, len(counts))
    return survivors, best


def altered_source(source):
    patches = (
        ("        rank.resize(count);", """        rank.resize(count);
        std::istringstream chosen(std::getenv("LRC_AUDIT_FILTERS"));
        for (auto& label : rank) if (!(chosen >> label)) throw std::logic_error("missing audit filter");"""),
        ("if (!sparse_mode && remaining * active.size() < found.size() + writes / 3)",
         'if (!sparse_mode && std::getenv("LRC_AUDIT_SPARSE"))'),
        ("        auto inspect = [&](Word candidate) {", """        auto inspect = [&](Word candidate) {
            std::cout << "candidate " << candidate << '\\n';"""),
    )
    for old, new in patches:
        assert source.count(old) == 1
        source = source.replace(old, new)
    return "#include <cstdlib>\n#include <sstream>\n" + source


def differential(root, compiler, labels, plan, source):
    ledger = [row for row in orientations(root / "main_overlap4_reduced.jsonl")
              if row["status"] in {"shards_closed", "closed"}]
    report = []
    with tempfile.TemporaryDirectory(prefix="tournament-r4-spot-") as directory:
        binary = Path(directory) / "audit.exe"
        subprocess.run([compiler, "-std=c++20", "-O3", "-march=native", "-x", "c++", "-", "-o", str(binary)],
                       input=altered_source(source), text=True, check=True, timeout=10)
        for name, expected in sorted(plan.items()):
            row = max((r for r in ledger if r["anchor"] == name), key=lambda r:r["best"])
            assert all(a == "?" or a == b for a, b in zip(expected, row["bits"], strict=True))
            occupying = literal_coverage(row["bits"], labels)
            required = set(sorted(occupying, key=lambda i:(occupying[i], i))[:4])
            unknown = [i for i, bit in enumerate(expected) if bit == "?"]
            indices = {unknown[j * len(unknown) // 8] for j in range(8)}
            cube = "".join("?" if i in indices else bit for i, bit in enumerate(row["bits"]))
            reference, best = literal_cube(cube, labels, required)
            assert reference
            for sparse, width in ((False, 6), (True, 8)):
                env = os.environ.copy()
                env.pop("LRC_AUDIT_SPARSE", None)
                if sparse:
                    env["LRC_AUDIT_SPARSE"] = "1"
                env["LRC_AUDIT_FILTERS"] = " ".join(map(str, sorted(required)))
                run = subprocess.run([str(binary), str(root / "local_catalog.bin"), str(root / "local_representatives.txt"),
                                      cube, "all", "2", "sieve", str(width), "0", str(1 << (8-width)), "4"],
                                     text=True, env=env, capture_output=True, check=True, timeout=4)
                *candidates, result = run.stdout.splitlines()
                values = [int(line.removeprefix("candidate ")) for line in candidates]
                result = json.loads(result)
                assert result["status"] == "closed" and result["best"] == best
                assert len(values) == len(reference) == result["checked"] and set(values) == reference
            report.append({"anchor": name, "required": sorted(required), "cube": cube,
                           "literal_faces": 256, "matched_assignments": len(reference), "best": best})
    return report


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--compiler", default="g++")
    parser.add_argument("--output", type=Path, default=Path("local_audit_r4.json"))
    args = parser.parse_args()
    started = time.monotonic()
    root = Path(__file__).resolve().parent
    files = (*LEDGERS, "main_audit.json", "anchor_enumeration.cpp", "regular_anchors.py", "local_catalog.bin",
             "local_representatives.txt", Path(__file__).name)
    hashes = {name: sha256((root / name).read_bytes()).hexdigest() for name in files}
    labels = array("H")
    labels.frombytes((root / "local_catalog.bin").read_bytes())
    assert len(labels) == 1 << 21 and set(labels) == set(range(456))
    basis = json.loads((root / "main_audit.json").read_bytes())
    plans = [dict(regular_schedule(13, True, r, o)) for r in (False, True) for o in (False, True)]
    production = production_receipts(root, labels, plans, basis)
    outside = {name: cube for name, cube in plans[-1].items() if name.startswith("reg-4-")}
    normalization_patterns = normalized_orbits(outside)
    results = differential(root, args.compiler, labels, outside, (root / "anchor_enumeration.cpp").read_text(encoding="utf-8"))
    assert all(sha256((root / name).read_bytes()).hexdigest() == value for name, value in hashes.items())
    summary = {"production": production, "outside_local_patterns": normalization_patterns, "r4_cubes_tested": len(results),
               "literal_faces_compared": sum(r["literal_faces"] for r in results),
               "matched_assignments": sum(r["matched_assignments"] for r in results), "seconds": time.monotonic()-started}
    args.output.write_text(json.dumps({**summary, "r4_controls": results, "files_sha256": hashes}, indent=2)+"\n",
                           encoding="utf-8")
    print(json.dumps(summary))


if __name__ == "__main__":
    main()
