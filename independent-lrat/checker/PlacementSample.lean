import PlacementAudit

/-!
Two fixed cubes and seven-vertex pattern words from production UNSAT
receipts. The expected support lists were checked against the production
catalogue-based encoder and the independent Python injection auditor.
The nonempty sample uses an untouched family from a 65-pattern CNF.
The empty sample is the family producing its CNF's initial empty clause.
-/

namespace TournamentLRAT.PlacementSample

open PlacementAudit

/-
p2-02-cert/results.jsonl, case p2-02, leaf 6, pattern word 367.
CNF SHA-256 f678451d1d429806580aaeee88b66e2f68ec9e05d86cb6ba6ef40542b47036b1.
-/
def nonemptyCube : String :=
  "11010011000?1101001110?1101??????110??????111??00110??0001??00011000111?11?110"

def expected367 : List (List Int) :=
  [[-30, -31, 32, -33, -54, -60, -75],
   [-29, -31, 32, -33, -53, -59, -72],
   [-29, -30, 32, -33, -53, -54, -59, -60, -72, 75],
   [-29, 30, 31, 32, 33, 38, 39, 40, 41, 42, 72, -75],
   [-29, 30, 31, 33, 38, 39, 40, 42, -46, 47, 72, 75],
   [-29, 30, 32, 33, -38, -39, -41, -42, -59, 60, -72, -75],
   [-28, -29, 30, -33, -37, -38, 39, -42, -53, 54, 72, -75],
   [-23, -29, 30, -33, -38, 39, -42, -53, 54, 72, -75],
   [-12, -39, -40, -42, -54, -60, -75],
   [-12, -39, -40, 41, -42, -60, -75],
   [23, -37, -38, 39, -42, 53, 54, -72, -75],
   [23, -37, 38, -39, -42, -53, -54, -72, -75],
   [23, -28, -29, -30, -33, 53, -54, -72, -75],
   [23, -28, -29, 30, -33, -37, 38, 39, -42, -72, -75],
   [23, -28, 29, -33, -37, 38, -42, 53, -72],
   [23, -28, 29, -30, -33, -37, -38, -39, -42, -72, -75],
   [23, -28, 29, 30, -33, -53, 54, -72, -75],
   [23, -28, 30, -33, -37, 39, -42, 54, -75],
   [23, 38, 39, 42, 46, 47, -53, -54, -72, 75],
   [23, 38, 39, 42, 46, 47, 53, 54, 72, -75],
   [28, -31, 32, 33, 37, 40, 41, 42],
   [28, 29, 30, -33, 46, 47, -59, 60, -72, -75],
   [28, 31, -32, 37, -40, -41],
   [28, 31, 32, -33, 37, -40, 41, -42],
   [29, -31, 32, 33, -46, -59, 72],
   [29, -30, 31, 32, -38, -39, 40, -41, -46, -47],
   [29, -30, 31, 32, 33, -38, -39, 40, 41, -42, 72, 75],
   [29, -30, 32, 33, -46, -47, -59, -60, 72, 75],
   [29, 30, 32, -33, -38, -39, -41, -42, -59, 60, 72, -75],
   [30, -31, 32, 33, -47, -60, 75],
   [38, -40, 41, 42, -46, -53, 72],
   [38, -39, 41, 42, -46, -47, -53, -54, 72, 75],
   [39, -40, 41, 42, -47, -54, 75]]

/-
p2-01-empty-cert/results.jsonl, case p2-01, leaf 551, part 10000, word 0.
CNF SHA-256 f92b1ca3a6407703bcc027b7d54a146f1f4f19560a07cadc668b4a79175fdb95.
-/
def emptyCube : String :=
  "11010011000?110101110011101??????110???0?011111??1111???1110??111100111111?101"

def sameTerms (cube : String) (word : Nat) (expected : List (List Int)) : Bool :=
  match parseCube cube with
  | none => false
  | some fixed =>
    let actual := codedPlacements fixed word
    (actual.length == expected.length) &&
    actual.all expected.contains &&
    expected.all actual.contains

theorem p2_02_sample : sameTerms nonemptyCube 367 expected367 = true := by
  decide +native

theorem p2_01_empty_sample : sameTerms emptyCube 0 [] = true := by
  decide +native

#print axioms p2_02_sample
#print axioms p2_01_empty_sample

end TournamentLRAT.PlacementSample
