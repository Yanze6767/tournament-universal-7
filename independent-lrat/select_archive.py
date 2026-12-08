"""Select an irredundant accepted LRAT cover and replay its exact artifacts."""

import argparse
from collections import defaultdict
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

from proof_archive import ROOT, read_rows, validate_proof

sys.path.insert(0, str(ROOT / "portfolio"))
from audit_partition import check_guard_inventory, exhaustive_parts, fix_guard, regenerate_cnf
from sat_cases import cases


SCHEMA = 1
BASIS_FIELDS = ("case", "cube", "guard_code", "total_leaves", "leaf_literals")


def basis_of(record):
    basis = {**{key: record[key] for key in BASIS_FIELDS},
             "outside_rotation": record.get("outside_rotation", False)}
    reverse_guard = record.get("guard_reversal", False)
    if type(reverse_guard) is not bool:
        raise ValueError("guard_reversal must be boolean")
    if reverse_guard:
        basis["guard_reversal"] = True
    return basis


def price(row):
    return row["archive_bytes"], row["proof_bytes"], row["archive_path"]


def fully_covered(coverage):
    return bool(coverage) and all(item["guards_covered"] == item["total_guards"] > 0
                                  for item in coverage.values())


def remember(receipts, key, candidate):
    previous = receipts.get(key)
    if previous is None or price(candidate) < price(previous):
        receipts[key] = candidate


def covered_subset(receipts):
    """Keep a size-aware irredundant cover. General weighted cover is not optimized."""
    if not exhaustive_parts(receipts):
        return None
    if len(receipts) == 1:
        return list(receipts.values())
    keys = list(receipts)
    positions = {tuple(abs(lit) for lit in key) for key in keys}
    if len(positions) == 1:
        # A complete set of distinct points on the same coordinates is already irredundant.
        return list(receipts.values())
    keep = receipts.copy()
    for signed in sorted(keys, key=lambda term: price(receipts[term]), reverse=True):
        former = keep.pop(signed)
        if not exhaustive_parts(keep):
            keep[signed] = former
    if not exhaustive_parts(keep):
        raise RuntimeError("selected split faces do not cover their parent guard")
    return list(keep.values())


def split_record(row, manifest, archive_root, directory):
    index = row["leaf"]
    if type(index) is not int or index not in manifest["sample_indices"]:
        raise ValueError(f"invalid leaf index {index} in {directory}")
    cube = fix_guard(manifest["cube"], manifest["leaf_literals"][index])
    choice = row.get("part", "")
    arcs = manifest.get("splits", {}).get(str(index), ())
    if (not isinstance(choice, str) or len(choice) != len(arcs) or set(choice) - {"0", "1"}
            or len(set(arcs)) != len(arcs)
            or any(type(a) is not int or not 1 <= a <= len(cube) or cube[a-1] != "?" for a in arcs)):
        raise ValueError(f"invalid split metadata for {row['case']}, leaf {index}")
    signed = tuple(sorted((a if b == "1" else -a for a, b in zip(arcs, choice)), key=abs))
    assigned = fix_guard(cube, signed)
    if assigned != row["cube"] or assigned.count("?") != row["free"]:
        raise ValueError(f"incorrect receipt cube for {row['case']}, leaf {index}, part {choice}")
    suffix = f"-{choice}" if choice else ""
    stem = f"{row['case']}-{index:05}{suffix}.lrat"
    gzipped = "stored_bytes" in row
    proof = directory / (stem + ".gz" if gzipped else stem)
    relative = proof.resolve().relative_to(archive_root)
    size = proof.stat().st_size
    if size != (row["stored_bytes"] if gzipped else row["proof_bytes"]):
        raise ValueError(f"unexpected stored size for {proof}")
    result = {k: row[k] for k in ("leaf", "cube", "free", "codes", "support", "variables",
                                  "clauses", "proof_bytes", "cnf_sha256", "lrat_sha256")}
    for optional in ("arc_clauses", "initial_empty_clause"):
        if optional in row:
            result[optional] = row[optional]
    result.update(part=choice, split=list(signed), archive_path=relative.as_posix(),
                  archive_bytes=size, factored=row.get("factored", False))
    return signed, result


def partition_directories(root):
    return [item.parent for item in sorted(root.glob("*/partition.json"))
            if (item.parent / "results.jsonl").is_file()]


def audited_cover(root, target, agreed, candidates, leaves_by_case):
    from status_check import audit_path, check_partition_audit

    sources = {}
    candidate_index = {key: tuple(options) for key, options in candidates.items()}
    for name in sorted(target):
        path = audit_path(name, root)
        if not path.is_file():
            raise ValueError(f"no completed independent audit for {name}: {path}")
        relative = path.resolve().relative_to(root)
        previous = path.stat()
        log_digest = sha256(path.read_bytes()).hexdigest()

        def remember_audited(key, matches, line_number):
            options = candidates[key]
            candidate = min((options[match] for match in matches), key=price)
            remember(leaves_by_case[name][candidate["leaf"]], tuple(candidate["split"]),
                     {**candidate, "audit_line": line_number})

        summary = check_partition_audit(path, name, agreed[name]["guards"], candidate_index,
                                        bind=remember_audited)
        current = path.stat()
        if (current.st_size, current.st_mtime_ns) != (previous.st_size, previous.st_mtime_ns):
            raise ValueError(f"completed audit changed during selection: {path}")
        sources[name] = {"path": relative.as_posix(), "sha256": log_digest, **summary}
    return sources


def select(archive_root, directories, requested, require_complete, *, audited_only=False):
    schedule = {case.id: case.cube for case in cases()}
    target = set(requested) if requested else {case.id for case in cases() if case.overlap > 1}
    if not target <= schedule.keys():
        raise ValueError(f"unknown cases {sorted(target - schedule.keys())}")

    if audited_only:
        from status_check import aligned, audit_candidate, digest, read_json, validate_inventory

        if directories:
            raise ValueError("audited-only selection requires all partition ledgers below the archive root")
        inventory = read_json(archive_root / "agreed-guard-inventory.json")
        validate_inventory(inventory, rederive=False)
        agreed = inventory["cases"]
        if any(agreed[name]["mode"] != "partition" for name in target):
            raise ValueError("audited-only generic selection uses partition cases; overlap one has its own dossier")
        audit_candidates = defaultdict(dict)
        leaves_by_case = {}
    directories = directories or partition_directories(archive_root)
    groups = {}
    excluded_support = 0
    excluded_legacy = 0
    for directory in directories:
        if not directory.resolve().is_relative_to(archive_root):
            raise ValueError(f"{directory} lies outside the archive root")
        manifests = json.loads((directory / "partition.json").read_text(encoding="utf-8"))
        by_case = {item["case"]: item for item in manifests}
        if len(by_case) != len(manifests):
            raise ValueError(f"duplicate case manifest in {directory}")
        active = {}
        for name, manifest in by_case.items():
            if name not in target:
                continue
            basis = basis_of(manifest)
            if basis["cube"] != schedule[name] or basis["total_leaves"] != len(basis["leaf_literals"]):
                raise ValueError(f"invalid guard basis in {directory} for {name}")
            if audited_only:
                expected = agreed[name]
                if not aligned(basis, expected):
                    continue
                if (basis["total_leaves"] != expected["guards"]
                        or digest(basis["leaf_literals"]) != expected["guards_sha256"]):
                    raise ValueError(f"agreed guard inventory mismatch in {directory} for {name}")
            key = json.dumps(basis, separators=(",", ":"))
            active[name] = groups.setdefault(key, (basis, defaultdict(dict)))[1]
            if audited_only:
                leaves_by_case[name] = active[name]
        for row in read_rows(directory / "results.jsonl"):
            name = row["case"]
            if row["status"] == "universal_candidate" and audited_only and name in target:
                raise ValueError(f"reported universal candidate in {directory}, case {name}")
            if name not in active:
                continue
            if row["status"] == "universal_candidate":
                raise ValueError(f"reported universal candidate in {directory}, case {name}")
            if row["status"] != "verified_unsat":
                continue
            if "support" not in row:
                excluded_legacy += 1
                continue
            if row["support"] != 0:
                excluded_support += 1
                continue
            signed, candidate = split_record(row, by_case[name], archive_root, directory)
            if audited_only:
                key = (name, candidate["leaf"], candidate["part"])
                remember(audit_candidates[key], audit_candidate(name, candidate, directory), candidate)
            else:
                remember(active[name][row["leaf"]], signed, candidate)

    if audited_only:
        sources = audited_cover(archive_root, target, agreed, audit_candidates, leaves_by_case)

    options = defaultdict(list)
    for basis, leaf_map in groups.values():
        result = []
        for index, receipts in sorted(leaf_map.items()):
            selected = covered_subset(receipts)
            if selected:
                result.extend(sorted(selected, key=lambda row: row["split"]))
        guards = len({row["leaf"] for row in result})
        if guards:
            amount = sum(row["archive_bytes"] for row in result)
            count = basis["total_leaves"]
            recorded = {**basis, "guards_covered": guards, "receipts": result}
            options[basis["case"]].append((-Fraction(guards, count), amount, len(result), recorded))
    records = [min(alternatives, key=lambda option: option[:3])[3]
               for _, alternatives in sorted(options.items())]
    document = {"schema": SCHEMA, "scope": "generic partition manifests",
                "requested_cases": sorted(target), "excluded_support_receipts": excluded_support,
                "excluded_legacy_receipts": excluded_legacy,
                "cases": records}
    if audited_only:
        document.update(audited_only=True, audit_sources=sources, inventory_sha256=digest(inventory))
    coverage, _ = check_selection(document)
    if (require_complete or audited_only) and not fully_covered(coverage):
        raise ValueError(f"not every requested case is covered: {coverage}")
    return document, coverage


def check_selection(document):
    if document["schema"] != SCHEMA:
        raise ValueError("unknown archive manifest schema")
    schedule = {case.id: case.cube for case in cases()}
    names = document["requested_cases"]
    if not set(names) <= schedule.keys() or len(set(names)) != len(names):
        raise ValueError("invalid case list")
    coverage = {name: {"guards_covered": 0, "total_guards": 0} for name in names}
    tasks = []
    for record in document["cases"]:
        name = record["case"]
        if name not in coverage or coverage[name]["total_guards"]:
            raise ValueError(f"unexpected or repeated case {name}")
        guards = check_guard_inventory(record, schedule[name])
        by_guard = defaultdict(set)
        for receipt in record["receipts"]:
            index = receipt["leaf"]
            signed = tuple(receipt["split"])
            if (type(index) is not int or not 0 <= index < len(guards)
                    or tuple(sorted(set(signed), key=abs)) != signed
                    or len({abs(lit) for lit in signed}) != len(signed)
                    or any(type(lit) is not int or not 1 <= abs(lit) <= 78 for lit in signed)
                    or signed in by_guard[index]):
                raise ValueError(f"invalid or repeated split at {name}, leaf {index}")
            guarded = fix_guard(schedule[name], guards[index])
            if any(guarded[abs(lit)-1] != "?" for lit in signed):
                raise ValueError(f"split uses a fixed arc at {name}, leaf {index}")
            expected = fix_guard(guarded, signed)
            if receipt["support"] != 0 or receipt["cube"] != expected or receipt["free"] != expected.count("?"):
                raise ValueError(f"invalid formula recipe at {name}, leaf {index}")
            by_guard[index].add(signed)
            tasks.append((name, receipt))
        if len(by_guard) != record["guards_covered"] or not all(map(exhaustive_parts, by_guard.values())):
            raise ValueError(f"an archived guard cover in {name} is incomplete")
        coverage[name] = {"guards_covered": len(by_guard), "total_guards": len(guards)}
    return coverage, tasks


def replay(name, receipt, root, checker, timeout):
    relative = Path(receipt["archive_path"])
    path = (root / relative).resolve()
    if (relative.is_absolute() or ".." in relative.parts
            or not path.is_relative_to(root) or path.stat().st_size != receipt["archive_bytes"]):
        raise ValueError(f"invalid archive path or size: {path}")
    cnf = regenerate_cnf(receipt, receipt["cube"])
    if sha256(cnf).hexdigest() != receipt["cnf_sha256"]:
        raise ValueError(f"regenerated DIMACS differs at {name}, leaf {receipt['leaf']}")
    with TemporaryDirectory(prefix="tournament-archive-") as temporary:
        directory = Path(temporary)
        formula, proof = directory / "leaf.cnf", directory / "leaf.lrat"
        formula.write_bytes(cnf)
        with proof.open("xb") as output:
            validate_proof(path, receipt["proof_bytes"], receipt["lrat_sha256"], copy_to=output)
        result = subprocess.run([checker, formula, proof], capture_output=True, check=True,
                                text=True, timeout=timeout)
        if result.stdout.strip() != "s VERIFIED UNSAT":
            raise ValueError(f"unexpected checker verdict for {path}: {result.stdout}")


def replay_task(task):
    replay(*task)


def main():
    if not __debug__:
        raise RuntimeError("proof audit requires Python assertions")
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest="command", required=True)
    choose = commands.add_parser("select")
    choose.add_argument("output", type=Path)
    choose.add_argument("directories", nargs="*", type=Path)
    choose.add_argument("--root", type=Path, default=ROOT)
    choose.add_argument("--case", action="append")
    choose.add_argument("--require-complete", action="store_true")
    choose.add_argument("--audited-only", action="store_true",
                        help="require a complete pinned cover from finished independent audit logs")
    verify = commands.add_parser("replay")
    verify.add_argument("manifest", type=Path)
    verify.add_argument("--root", type=Path, default=ROOT)
    verify.add_argument("--checker", required=True, type=Path)
    verify.add_argument("--limit", type=int)
    verify.add_argument("--timeout", type=float, default=60)
    verify.add_argument("--workers", type=int, default=1)
    args = parser.parse_args()
    root = args.root.resolve(strict=True)
    if args.command == "select":
        document, coverage = select(root, args.directories, args.case, args.require_complete,
                                    audited_only=args.audited_only)
        with args.output.open("x", encoding="utf-8", newline="\n") as output:
            print(json.dumps(document, separators=(",", ":")), file=output)
        chosen = [row for record in document["cases"] for row in record["receipts"]]
        print(json.dumps({"coverage": coverage, "all_requested_cases_covered": fully_covered(coverage),
                          "selected_receipts": len(chosen),
                          "selected_archive_bytes": sum(row["archive_bytes"] for row in chosen)}))
    else:
        if args.timeout <= 0 or args.workers <= 0 or (args.limit is not None and args.limit <= 0):
            parser.error("replay limits must be positive")
        document = json.loads(args.manifest.read_text(encoding="utf-8"))
        coverage, tasks = check_selection(document)
        checker = args.checker.resolve(strict=True)
        queue = ((name, receipt, root, checker, args.timeout) for name, receipt in tasks[:args.limit])
        if args.workers == 1:
            verified = sum(1 for _ in map(replay_task, queue))
        else:
            with ProcessPoolExecutor(max_workers=args.workers) as pool:
                verified = sum(1 for _ in pool.map(replay_task, queue))
        print(json.dumps({"coverage_declared": coverage,
                          "all_requested_cases_covered": fully_covered(coverage),
                          "selected_receipts": len(tasks),
                          "fresh_lean_checks": verified, "selected_replay_complete": verified == len(tasks)}))


if __name__ == "__main__":
    main()
