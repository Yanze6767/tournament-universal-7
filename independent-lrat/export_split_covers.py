"""Write signed split covers from a validated selected archive manifest as Lean JSON input."""

import argparse
import json
from pathlib import Path

from select_archive import check_selection


def export(document, case=None, guard=None):
    coverage, _ = check_selection(document)
    names = [case] if case is not None else sorted(coverage)
    records = {record["case"]: record for record in document["cases"]}
    if not names or any(name not in records for name in names):
        raise ValueError("the selected case list contains a missing case")
    if guard is not None and case is None:
        raise ValueError("a single guard requires a case")
    covers = []
    for name in names:
        by_guard = [[] for _ in range(coverage[name]["total_guards"])]
        for receipt in records[name]["receipts"]:
            by_guard[receipt["leaf"]].append(receipt["split"])
        if guard is not None:
            if not 0 <= guard < len(by_guard):
                raise ValueError(f"guard {guard} is out of range in {name}")
            by_guard = [by_guard[guard]]
        for split_cover in by_guard:
            if not split_cover:
                raise ValueError(f"the manifest omits a requested guard of {name}")
            covers.append(sorted(split_cover))
    return covers


def main():
    if not __debug__:
        raise RuntimeError("manifest validation requires Python assertions")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("manifest", type=Path)
    parser.add_argument("--case")
    parser.add_argument("--guard", type=int)
    args = parser.parse_args()
    try:
        document = json.loads(args.manifest.read_text(encoding="utf-8"))
        covers = export(document, args.case, args.guard)
    except (OSError, KeyError, TypeError, ValueError) as error:
        parser.error(str(error))
    print(json.dumps(covers, separators=(",", ":")))


if __name__ == "__main__":
    main()
