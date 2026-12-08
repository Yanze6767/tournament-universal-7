"""Check manuscript coverage against the agreed guard schedule and persisted audit logs."""

import argparse
from collections import Counter, defaultdict
from dataclasses import dataclass
from hashlib import sha256
import json
from pathlib import Path
import re
import sys

from guard_rotation import REVERSAL_CASE, REVERSAL_GUARD
from proof_archive import ROOT, read_rows
from sat_cases import cases

sys.path.insert(0, str(ROOT / "portfolio"))
from audit_partition import (
    EDGES, exhaustive_parts, independently_quotient_reversal,
    independently_quotient_rotation, labelled_words, placements_by_injection,
)
from audit_r1 import calculate_guards, regenerate_families


EXPECTED_CASES = 23
EXPECTED_GUARDS = 19_218
R1 = "p1-01"
R1_CODES = (65538, 524416)
SHA = re.compile(r"^[a-f0-9]{64}$")


def read_json(path):
    return json.loads(path.read_text(encoding="utf-8"))


def positive(value):
    return type(value) is int and value > 0


def digest(value):
    data = json.dumps(value, sort_keys=True, separators=(",", ":")).encode("utf-8")
    return sha256(data).hexdigest()


def raw_inventory():
    records = read_json(ROOT / "portfolio/all_partition_inventory.json")["cases"]
    table = {row["case"]: row for row in records}
    if len(table) != len(records):
        raise ValueError("duplicate name in raw guard inventory")
    return table


def convention(case, raw):
    if case.id == R1:
        return {"mode": "overlap-one-dossier", "guard_codes": list(R1_CODES), "cube": case.cube}
    rotation = case.id.startswith("p4-") and case.id.endswith(("-c000", "-c111"))
    signed = case.id == REVERSAL_CASE
    return {"mode": "partition", "cube": case.cube,
            "outside_rotation": rotation, "guard_reversal": signed,
            "guard_code": REVERSAL_GUARD if signed else raw[case.id]["guard_code"]}


def derive_inventory():
    raw = raw_inventory()
    inventory = {}
    for case in cases():
        expected = convention(case, raw)
        if case.id == R1:
            fixed = {arc: bit == "1" for arc, bit in zip(EDGES, case.cube, strict=True) if bit != "?"}
            free = {arc: 1 << i for i, arc in enumerate(e for e in EDGES if e not in fixed)}
            family, projections = regenerate_families(fixed, free, R1_CODES)
            guards = calculate_guards(fixed, free, family)
            expected["candidate_projections"] = projections
        else:
            code = expected["guard_code"]
            guards = placements_by_injection(case.cube, code)
            if expected["outside_rotation"]:
                guards = independently_quotient_rotation(case.cube, guards)
            if expected["guard_reversal"]:
                if (((1 << 21) - 1) ^ code) not in labelled_words(code):
                    raise ValueError(f"guard of {case.id} is not self-converse")
                guards = independently_quotient_reversal(case.cube, guards)
            if not expected["outside_rotation"] and not expected["guard_reversal"]:
                if len(guards) != raw[case.id]["leaves"]:
                    raise ValueError(f"raw inventory mismatch in {case.id}")
        if not guards or () in guards:
            raise ValueError(f"empty or uninformative guard inventory in {case.id}")
        inventory[case.id] = {**expected, "guards": len(guards), "guards_sha256": digest(guards)}
    return {"cases": inventory, "total_guards": sum(item["guards"] for item in inventory.values())}


def validate_inventory(inventory, rederive):
    schedule = {case.id: case for case in cases()}
    entries = inventory["cases"]
    if len(schedule) != EXPECTED_CASES or set(entries) != set(schedule):
        raise ValueError("agreed inventory does not have exactly the 23 scheduled cases")
    raw = raw_inventory()
    for name, record in entries.items():
        expected = convention(schedule[name], raw)
        if any(record.get(key) != value for key, value in expected.items()):
            raise ValueError(f"guard convention changed for {name}")
        if not positive(record["guards"]) or not SHA.fullmatch(record["guards_sha256"]):
            raise ValueError(f"missing immutable guard count or digest in {name}")
    actual = sum(record["guards"] for record in entries.values())
    if actual != inventory["total_guards"] or actual != EXPECTED_GUARDS or entries[R1]["guards"] != 78:
        raise ValueError("agreed initial guard total has changed")
    if rederive and inventory != derive_inventory():
        raise ValueError("pinned guard inventory differs from independent regeneration")


@dataclass(frozen=True)
class Candidate:
    split: tuple[int, ...]
    proof_bytes: int
    cnf_bytes: int | None
    cnf_sha256: str
    lrat_sha256: str

    def identity(self):
        return self.split, self.cnf_sha256, self.lrat_sha256


def aligned(manifest, agreed):
    return (manifest["cube"] == agreed["cube"] and manifest["guard_code"] == agreed["guard_code"]
            and manifest.get("outside_rotation", False) is agreed["outside_rotation"]
            and manifest.get("guard_reversal", False) is agreed["guard_reversal"])


def audit_candidate(name, receipt, directory):
    for field in ("cnf_sha256", "lrat_sha256"):
        if not SHA.fullmatch(receipt[field]):
            raise ValueError(f"invalid {field} in {directory}")
    suffix = f"-{receipt['part']}" if receipt["part"] else ""
    cnf = directory / f"{name}-{receipt['leaf']:05}{suffix}.cnf"
    return Candidate(
        tuple(receipt["split"]), receipt["proof_bytes"], cnf.stat().st_size if cnf.is_file() else None,
        receipt["cnf_sha256"], receipt["lrat_sha256"],
    )


def load_receipts(entries):
    from select_archive import split_record

    terms = defaultdict(lambda: defaultdict(set))
    candidates = defaultdict(set)
    attempts = defaultdict(Counter)
    for path in sorted(ROOT.glob("*/partition.json")):
        directory = path.parent
        ledger = directory / "results.jsonl"
        if not ledger.is_file():
            continue
        manifests = read_json(path)
        active = {}
        seen = set()
        for manifest in manifests:
            name = manifest["case"]
            if name not in entries:
                raise ValueError(f"unexpected case in {path}: {name}")
            if name in seen or name == R1:
                raise ValueError(f"duplicate or special dossier case in {path}: {name}")
            seen.add(name)
            agreed = entries[name]
            if not aligned(manifest, agreed):
                continue
            literals = manifest["leaf_literals"]
            if (manifest["total_leaves"] != agreed["guards"] or len(literals) != agreed["guards"]
                    or digest(literals) != agreed["guards_sha256"]):
                raise ValueError(f"agreed guard inventory mismatch in {path}: {name}")
            samples = manifest["sample_indices"]
            if (any(type(i) is not int or not 0 <= i < agreed["guards"] for i in samples)
                    or len(set(samples)) != len(samples)):
                raise ValueError(f"invalid selected guards in {path}: {name}")
            active[name] = manifest
        for row in read_rows(ledger):
            name = row["case"]
            if row["status"] == "universal_candidate":
                raise ValueError(f"universal candidate reported in {ledger}: {name}")
            if name not in active:
                continue
            attempts[name][row["status"]] += 1
            if row["status"] != "verified_unsat" or row.get("support") != 0:
                continue
            signed, result = split_record(row, active[name], ROOT, directory)
            candidate = audit_candidate(name, result, directory)
            terms[name][result["leaf"]].add(signed)
            candidates[name, result["leaf"], result["part"]].add(candidate)
    return terms, candidates, attempts


def check_partition_audit(path, name, expected, candidates, *, bind=None):
    """Check logged coverage, optionally binding each usable row to exact proof bytes."""
    with path.open(encoding="utf-8") as stream:
        header = json.loads(next(stream))
        if any(header.get(key) != {name: expected}
               for key in ("independently_verified_guard_counts", "receipt_covered_leaves")):
            raise ValueError("audit header has incorrect case or count")
        matched = defaultdict(set)
        rows = 0
        exact = 0
        ambiguous = 0
        keys = ("cnf_sha256", "lrat_sha256", "split")
        for line_number, line in enumerate(stream, 2):
            if not line.endswith("\n"):
                raise ValueError("audit has an unterminated result")
            row = json.loads(line)
            i, part = row["leaf"], row["part"]
            if (row["case"] != name or row["verified_lrat"] is not True
                    or type(i) is not int or not 0 <= i < expected
                    or not isinstance(part, str) or set(part) - {"0", "1"}
                    or not positive(row["lrat_bytes"]) or not positive(row["cnf_bytes"])):
                raise ValueError("audit has an invalid or unrelated result")
            possible = {
                candidate for candidate in candidates.get((name, i, part), ())
                if candidate.proof_bytes == row["lrat_bytes"]
                and candidate.cnf_bytes in (None, row["cnf_bytes"])
            }
            if any(key in row for key in keys):
                if not all(key in row for key in keys):
                    raise ValueError("audit has only some of the signed recipe fields")
                if (not all(type(row[k]) is str and SHA.fullmatch(row[k]) for k in keys[:2])
                        or type(row["split"]) is not list
                        or any(type(literal) is not int for literal in row["split"])):
                    raise ValueError("audit has malformed signed recipe fields")
                possible = {
                    candidate for candidate in possible
                    if candidate.cnf_sha256 == row["cnf_sha256"]
                    and candidate.lrat_sha256 == row["lrat_sha256"]
                    and list(candidate.split) == row["split"]
                }
                exact += 1
            if not possible:
                raise ValueError(f"audit result has no approved archived receipt for leaf {i}, part {part}")
            regions = {candidate.split for candidate in possible}
            if bind is not None and len({candidate.identity() for candidate in possible}) != 1:
                ambiguous += 1
            elif len(regions) == 1:
                region, = regions
                if region in matched[i]:
                    raise ValueError(f"audit repeats the same split region in guard {i}")
                matched[i].add(region)
                if bind is not None:
                    bind((name, i, part), possible, line_number)
            else:
                ambiguous += 1
            rows += 1
    complete = sum(exhaustive_parts(matched[i]) for i in range(expected))
    if complete != expected:
        raise ValueError(f"audit establishes only {complete}/{expected} unambiguous guard covers")
    return {"lean_checks_logged": rows, "audited_guards": complete,
            "rows_with_exact_recipe_ids": exact, "ambiguous_legacy_rows": ambiguous}


def check_r1(agreed, audit_file):
    dossier = ROOT / "portfolio/r1-campaign"
    summary = read_json(dossier / "summary.json")
    rows = summary["rows"]
    count = agreed["guards"]
    if sorted(summary["selected"]) != list(range(count)) or [r["index"] for r in rows] != list(range(count)):
        raise ValueError("overlap-one dossier omits or repeats a guard")
    if digest([row["fixed"] for row in rows]) != agreed["guards_sha256"]:
        raise ValueError("overlap-one signed guards differ from the agreed basis")
    totals = Counter()
    for row in rows:
        if row["status"] != "lrat_verified":
            raise ValueError("overlap-one dossier contains an unverified guard")
        for ext in ("cnf", "lrat"):
            path = dossier / f"r1-{row['index']:03}.{ext}"
            size = row[f"{ext}_bytes"]
            if (not positive(size) or path.stat().st_size != size
                    or not SHA.fullmatch(row[f"{ext}_sha256"])):
                raise ValueError(f"unexpected size or digest for {path}")
            totals[ext] += size
    result = {"solver_covered_guards": count, "status": "solver_receipts_only"}
    if audit_file.is_file():
        logged = read_json(audit_file)
        patterns = read_json(ROOT / "portfolio/whole.json")["families"]
        if (logged.get("reran_lrat") is not True or logged["orbit_guards"] != count
                or logged["audited_cnfs"] != count or logged["patterns"] != len(patterns)
                or logged["candidate_projections"] != agreed["candidate_projections"]
                or any(logged[f"{ext}_bytes"] != totals[ext] for ext in totals)):
            raise ValueError("overlap-one audit does not match the agreed dossier totals")
        result.update(status="audit_log_validated", lean_checks_logged=count, audited_guards=count)
    return result


def audit_path(name, archive_root=ROOT):
    if name == "p2-02":
        return archive_root / "p2-02-independent-audit.jsonl"
    suffix = ".guard-reversal" if name == REVERSAL_CASE else ""
    return archive_root / "completed-audits" / f"{name}{suffix}.jsonl"


def status(inventory, p1_audit):
    entries = inventory["cases"]
    terms, candidates, attempts = load_receipts(entries)
    reports = {}
    for name, agreed in entries.items():
        result = {"expected_guards": agreed["guards"]}
        reports[name] = result
        try:
            if name == R1:
                result.update(check_r1(agreed, p1_audit))
                continue
            covered = sum(exhaustive_parts(parts) for parts in terms[name].values())
            result.update(solver_covered_guards=covered, solver_receipt_statuses=attempts[name],
                          status="solver_receipts_only" if covered == agreed["guards"] else "open")
            path = audit_path(name)
            if path.is_file():
                result.update(check_partition_audit(path, name, agreed["guards"], candidates))
                result["status"] = "audit_log_validated"
        except (StopIteration, IndexError, KeyError, OSError, ValueError) as error:
            result.update(status="invalid_evidence", error=str(error))
    completed = sum(record["status"] == "audit_log_validated" for record in reports.values())
    return {"mode": "structural validation of persisted logs and recipes; no new proof replay",
            "inventory_sha256": digest(inventory), "expected_guards_total": inventory["total_guards"],
            "validated_case_audits": completed, "expected_case_audits": EXPECTED_CASES,
            "finalization_gate_passed": completed == EXPECTED_CASES, "cases": reports}


def main():
    if not __debug__:
        raise RuntimeError("inventory audit requires Python assertions")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--inventory", type=Path, default=ROOT / "agreed-guard-inventory.json")
    parser.add_argument("--p1-audit", type=Path, default=ROOT / "p1-01-independent-audit.json")
    parser.add_argument("--derive-inventory", action="store_true")
    parser.add_argument("--require-final", action="store_true")
    args = parser.parse_args()
    if args.derive_inventory:
        if args.require_final:
            parser.error("choose inventory derivation or validation")
        inventory = derive_inventory()
        validate_inventory(inventory, rederive=False)
        print(json.dumps(inventory, indent=2))
        return
    inventory = read_json(args.inventory)
    validate_inventory(inventory, rederive=args.require_final)
    report = status(inventory, args.p1_audit)
    print(json.dumps(report, indent=2))
    if args.require_final and not report["finalization_gate_passed"]:
        raise SystemExit(1)


if __name__ == "__main__":
    main()
