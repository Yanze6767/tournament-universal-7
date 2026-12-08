import FlatReceipt
import PlacementSample

namespace TournamentLRAT.FlatSample

open OverlapAudit FlatReceipt PlacementSample

/-!
The smallest archived p2-01 receipt is included here as explicit DIMACS
and LRAT bytes. Its leaf is 551 and its part is 10000. The CNF SHA-256 is
f92b1ca3a6407703bcc027b7d54a146f1f4f19560a07cadc668b4a79175fdb95.
The LRAT SHA-256 is
cf7edad2f1419e5c72c5211515fd88d0108965c825048c74cab146bad23bb509.
-/

def units : List Int :=
  [1, 2, -3, 4, -5, -6, 7, 8, -9, -10, -11, 13, 14, -15, 16, -17, 18, 19, 20,
   -21, -22, 23, 24, 25, -26, 27, 34, 35, -36, -40, -42, 43, 44, 45, 46, 47, 50,
   51, 52, 53, 57, 58, 59, -60, 63, 64, 65, 66, -67, -68, 69, 70, 71, 72,
   73, 74, 76, -77, 78]

def emptyFormula : ByteArray :=
  ("p cnf 78 60\n" ++ String.join (units.map (fun n => toString n ++ " 0\n")) ++ " 0\n").toUTF8

def emptyProof : ByteArray := "61 0 60 0\n".toUTF8

def accepted : Except String Bool → Bool
  | .ok true => true
  | _ => false

theorem accepted_iff {r : Except String Bool} : accepted r = true ↔ r = .ok true := by
  cases r with
  | error message => simp [accepted]
  | ok b => cases b <;> simp [accepted]

def unprovedClause : Except String Bool → Bool
  | .error message => message == "unsupported or unproved clause in flat recipe"
  | _ => false

theorem archived_p2_01_receipt :
    checkFlat emptyCube [0] emptyFormula emptyProof = .ok true :=
  accepted_iff.mp (by decide +native)

theorem archived_p2_01_leaf_excluded :
    ∃ cube, PlacementAudit.parseCube emptyCube = some cube ∧
      ∀ T, oriented T → PlacementAudit.respects T cube → ¬ universalAt7 T :=
  checkFlat_sound archived_p2_01_receipt

theorem omitting_required_type_rejected :
    unprovedClause (checkFlat emptyCube [] emptyFormula emptyProof) = true := by
  decide +native

/-- Variable 12 is free in this leaf. An extra assertion of it is
unsupported, although the original empty clause still makes the
modified DIMACS formula unsatisfiable. -/
def formulaBadUnit : ByteArray :=
  ("p cnf 78 61\n" ++ String.join (units.map (fun n => toString n ++ " 0\n")) ++ " 0\n12 0\n").toUTF8

def proofBadUnit : ByteArray := "62 0 60 0\n".toUTF8

theorem lrat_alone_accepts_extra_unit :
    checkBytes formulaBadUnit proofBadUnit = .ok true :=
  accepted_iff.mp (by decide +native)

theorem semantic_check_rejects_extra_unit :
    unprovedClause (checkFlat emptyCube [0] formulaBadUnit proofBadUnit) = true := by
  decide +native

#print axioms archived_p2_01_leaf_excluded

end TournamentLRAT.FlatSample
