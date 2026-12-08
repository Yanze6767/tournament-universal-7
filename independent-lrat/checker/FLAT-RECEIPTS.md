# Semantic replay for flat SAT receipts

`FlatReceipt.checkFlat` takes a fixed-arc cube, the list of required seven-vertex
tournament words, a DIMACS file, and an LRAT proof. It reconstructs the arc
conjunction corresponding to each selector and checks each parsed clause against
the cube or a placement requirement. That check regenerates the complete placement
family for each supplied word in Lean. It then invokes Lean's verified LRAT
checker. The theorem `checkFlat_sound` turns acceptance into an exclusion of
seven-universal tournaments extending the supplied cube.

`FastPlacement.checkFlatFast` precomputes the 13-bit destination masks for each
host neighbor and requested orientation. `enumerateMasked_eq` proves equality
with the reference enumeration, including row order. `checkFlatFast_eq` proves
the same verdict for all inputs, and `checkFlatFast_sound` states the same
exclusion theorem. Both exclusion theorems use standard Lean axioms.

The replay tool targets unpruned, unfactored recipes without generated arc
clauses. The exclusion applies to the supplied cube. A whole-campaign argument
also needs to join covered leaf cubes to their parent cases and account for the
remaining recipe forms.

## Reproduce the archive checks

From `independent-lrat`, run the command below with Python 3.11 or newer and
Lean 4.36's `lake` installed.

```text
python -B checker/flat_smoke.py --reference
```

The program reads records from the two sample campaign directories, reconstructs
their exact CNFs and checks both manifest SHA-256 digests. It then builds Lean in
a temporary directory and checks both recipes. Omit `--reference` to use the
optimized enumerator alone. To choose an arbitrary archived flat recipe, give
its campaign directory and receipt stem.

```text
python -B checker/flat_smoke.py p2-02-cert p2-02-00006
```

With the Lean libraries already built, `lake env lean FlatReplay.lean` in this
directory also accepts extracted files directly. Set the following environment
variables before running it.

| Variable | Value |
| --- | --- |
| `TOURNAMENT_FLAT_CUBE` | 78 characters, one of `0`, `1`, or `?` per host arc in lexicographic pair order |
| `TOURNAMENT_FLAT_WORDS` | Comma-separated 21-bit tournament codes in decimal |
| `TOURNAMENT_FLAT_CNF` | Path to the DIMACS file |
| `TOURNAMENT_FLAT_LRAT` | Path to the raw LRAT file |
| `TOURNAMENT_FLAT_REFERENCE` | Optional, set to `1` to also run the reference enumerator |

`FlatSample.lean` gives a self-contained check of the 319-byte
`p2-01-00551-10000` formula and its 10-byte LRAT proof. It uses a finite native
decision for archive acceptance and tests rejection of omitted requirements and
an unsupported extra unit.

The second sample, `p2-02-00006`, has 65 required types and 156,379 clauses.
In two local Lean runs its reference and cached check times were 24.8 seconds
and 8.5 seconds, respectively. A separate instrumented reference run spent
17.5 seconds enumerating placements, about 82 percent of the measured stages.
