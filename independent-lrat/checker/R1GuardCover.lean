import GuardCover

/-!
The overlap-one dossier indexes its guards by bit positions among the
thirty-six free arcs. Convert those positions to the common absolute
DIMACS arc IDs, then use the general guard-cover checker.
-/

namespace TournamentLRAT.R1GuardCover

open OverlapAudit PlacementAudit GuardCover

def cube : String := satCubeWords.headD ""

def word : Nat := 65538

def paleyMultiply (factor : Nat) (i : HostVertex) : HostVertex :=
  if i.val < 7 then ⟨(factor * i.val) % 7, by omega⟩ else i

def simultaneousNegation (i : HostVertex) : HostVertex :=
  if i.val < 7 then ⟨(7 - i.val) % 7, by omega⟩
  else ⟨6 + (7 - (i.val - 6)) % 7, by omega⟩

def moves : List GuardCover.Move :=
  [1,2,4].flatMap fun factor =>
    [⟨paleyMultiply factor, false⟩, ⟨simultaneousNegation ∘ paleyMultiply factor, true⟩]

def freeIds : List Int :=
  cube.toList.zipIdx.filterMap fun (mark, index) =>
    if mark == '?' then some (Int.ofNat (index + 1)) else none

def signedGuard (masks : Nat × Nat) : Option (List Int) :=
  let (positive, negative) := masks
  if (positive &&& negative) != 0 || (positive ||| negative) ≥ 2 ^ freeIds.length then none
  else some (freeIds.zipIdx.filterMap fun (id, freeIndex) =>
    if positive.testBit freeIndex then some id
    else if negative.testBit freeIndex then some (-id)
    else none)

def signedGuards (masks : List (Nat × Nat)) : Option (List (List Int)) :=
  masks.mapM signedGuard

def pullTerm (m : GuardCover.Move) (guard : Placement) : Placement :=
  FlatReceipt.normalizeTerm (guard.map m.pull)

def inventory (parent : Fixed) (archive : List Placement) : Bool :=
  let generated := guardFamily parent word
  let images := moves.flatMap fun m => archive.map (pullTerm m)
  (freeIds.length == 36) &&
  (moves.length == 6) &&
  moves.all (fun m => injectiveCheck m.label && m.keeps parent) &&
  (archive.length == 78) &&
  (archive.eraseDups.length == 78) &&
  (generated.length == 234) &&
  generated.all images.contains &&
  archive.all (fun guard => moves.any fun m => generated.contains (pullTerm m guard))

def check (masks : List (Nat × Nat)) : Bool :=
  match parseCube cube, signedGuards masks with
  | some parent, some signed =>
    match readGuards signed with
    | some archive => inventory parent archive && coversOrbit parent word archive moves
    | none => false
  | _, _ => false

theorem check_sound {masks : List (Nat × Nat)} (h : check masks = true) :
    ∃ parent signed archive, parseCube cube = some parent ∧ signedGuards masks = some signed ∧
      readGuards signed = some archive ∧
      ∀ T, oriented T → respects T parent → universalAt7 T →
        ∃ guard ∈ archive, ∃ S : Host,
          Equivalent T S ∧ oriented S ∧ universalAt7 S ∧ respects S (leafCube parent guard) := by
  cases hp : parseCube cube with
  | none => simp [check, hp] at h
  | some parent =>
    cases hs : signedGuards masks with
    | none => simp [check, hp, hs] at h
    | some signed =>
      cases ha : readGuards signed with
      | none => simp [check, hp, hs, ha] at h
      | some archive =>
        have ok : coversOrbit parent word archive moves = true := by
          have both : (inventory parent archive && coversOrbit parent word archive moves) = true := by
            simpa [check, hp, hs, ha] using h
          exact (Bool.and_eq_true_iff.mp both).2
        exact ⟨parent, signed, archive, rfl, rfl, ha, fun _ => coversOrbit_sound ok⟩

#print axioms check_sound

end TournamentLRAT.R1GuardCover
