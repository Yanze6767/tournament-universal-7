"""Build little-endian orientation data from the independent Python census."""

from array import array
import argparse
from itertools import permutations
from pathlib import Path
import sys

from check_tournament import _encode, _row_masks, arc_positions, from_arc_code, tournament_types


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path)
    args = parser.parse_args()
    args.directory.mkdir(parents=True, exist_ok=True)
    labels = array("H", [0]) * (1 << 21)
    permutations_of_vertices = tuple(permutations(range(7)))
    pairs = arc_positions(7)
    least = []
    for identity, representative in enumerate(tournament_types(7), 1):
        masks = _row_masks(from_arc_code(7, representative))
        words = {_encode(masks, perm, pairs) for perm in permutations_of_vertices}
        least.append((min(words), identity))
        for word in words:
            if labels[word]:
                raise RuntimeError("two type orbits meet")
            labels[word] = identity
    if 0 in labels or len(least) != 456:
        raise RuntimeError("incomplete seven-point catalogue")

    remap = [0] * (len(least) + 1)
    representatives = []
    for new, (min_word, old) in enumerate(sorted(least)):
        remap[old] = new
        representatives.append(str(min_word))
    table = array("H", (remap[i] for i in labels))
    if sys.byteorder != "little":
        table.byteswap()
    with (args.directory / "local_catalog.bin").open("xb") as output:
        table.tofile(output)
    (args.directory / "local_representatives.txt").write_text("\n".join(representatives)+"\n",
                                                              encoding="ascii", newline="\n")
    print(f"{len(table)} labelled tournaments, {len(least)} isomorphism types")


if __name__ == "__main__":
    main()
