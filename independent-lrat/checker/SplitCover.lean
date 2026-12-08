import Lean.Data.Json.Parser
import Std.Sat.CNF.Unit

namespace TournamentLRAT.SplitCover

open Std.Sat

abbrev SignedArc := Nat × Bool
abbrev Cube := List SignedArc

def Holds (assignment : Nat → Bool) (cube : Cube) : Prop :=
  ∀ lit ∈ cube, assignment lit.1 = lit.2

def Covered (assignment : Nat → Bool) (cubes : List Cube) : Prop :=
  ∃ cube ∈ cubes, Holds assignment cube

def omitArc (arc : Nat) (cube : Cube) : Cube :=
  cube.filter fun lit => decide (lit.1 ≠ arc)

def restrict (arc : Nat) (value : Bool) (cubes : List Cube) : List Cube :=
  (cubes.filter fun cube => cube.all fun lit => decide (lit.1 ≠ arc ∨ lit.2 = value)).map
    (omitArc arc)

theorem restrict_iff {assignment : Nat → Bool} {arc : Nat} {value : Bool} (cubes : List Cube)
    (h : assignment arc = value) : Covered assignment (restrict arc value cubes) ↔
      Covered assignment cubes := by
  simp only [Covered, restrict, List.mem_map, List.mem_filter, List.all_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨residual, ⟨cube, ⟨hm, agrees⟩, rfl⟩, hw⟩
    refine ⟨cube, hm, ?_⟩
    intro lit hl
    by_cases isArc : lit.1 = arc
    · have sign := (agrees lit hl).resolve_left (fun different => different isArc)
      exact (congrArg assignment isArc).trans (h.trans sign.symm)
    · exact hw lit (by simp [omitArc, hl, isArc])
  · rintro ⟨cube, hm, hw⟩
    refine ⟨omitArc arc cube, ⟨cube, ⟨hm, ?_⟩, rfl⟩, ?_⟩
    · intro lit hl
      by_cases isArc : lit.1 = arc
      · exact Or.inr ((hw lit hl).symm.trans ((congrArg assignment isArc).trans h))
      · exact Or.inl isArc
    · intro lit hl
      exact hw lit (List.mem_filter.mp hl).1

def coversWith : List Nat → List Cube → Bool
  | [], cubes => cubes.any List.isEmpty
  | arc :: remaining, cubes =>
    cubes.any List.isEmpty ||
      (!cubes.isEmpty &&
        (coversWith remaining (restrict arc false cubes) &&
         coversWith remaining (restrict arc true cubes)))

/-- Exhaustive Shannon splitting with a finite list of all signed arc identifiers as fuel. -/
def check (cubes : List Cube) : Bool :=
  coversWith ((cubes.flatMap fun cube => cube.map Prod.fst).eraseDups) cubes

theorem covered_of_empty_cube {cubes : List Cube} (h : cubes.any List.isEmpty = true)
    (assignment : Nat → Bool) : Covered assignment cubes := by
  obtain ⟨cube, hm, empty⟩ := List.any_eq_true.mp h
  cases cube with
  | nil => exact ⟨[], hm, by simp [Holds]⟩
  | cons => simp at empty

theorem coversWith_sound (pivots : List Nat) (cubes : List Cube)
    (accepted : coversWith pivots cubes = true) (assignment : Nat → Bool) :
    Covered assignment cubes := by
  induction pivots generalizing cubes with
  | nil => exact covered_of_empty_cube accepted assignment
  | cons arc remaining ih =>
    rw [coversWith] at accepted
    rcases Bool.or_eq_true_iff.mp accepted with empty | branches
    · exact covered_of_empty_cube empty assignment
    · obtain ⟨_, both⟩ := Bool.and_eq_true_iff.mp branches
      obtain ⟨left, right⟩ := Bool.and_eq_true_iff.mp both
      cases h : assignment arc
      · exact (restrict_iff cubes h).mp (ih _ left)
      · exact (restrict_iff cubes h).mp (ih _ right)

/-- Every assignment satisfies at least one subcube of an accepted split cover. -/
theorem check_sound {cubes : List Cube} (accepted : check cubes = true)
    (assignment : Nat → Bool) : Covered assignment cubes :=
  coversWith_sound _ cubes accepted assignment

/-- Archive notation uses a positive integer for a true arc and a negative integer for false. -/
def fromSigned (cubes : List (List Int)) : List Cube :=
  cubes.map fun cube => cube.map fun arc => (arc.natAbs, decide (0 < arc))

def checkSigned (cubes : List (List Int)) : Bool :=
  (cubes.all fun cube => cube.all fun arc => decide (arc ≠ 0)) && check (fromSigned cubes)

theorem checkSigned_sound {cubes : List (List Int)} (accepted : checkSigned cubes = true)
    (assignment : Nat → Bool) : Covered assignment (fromSigned cubes) :=
  check_sound (Bool.and_eq_true_iff.mp accepted).2 assignment

abbrev SplitCovers := List (List (List Int))

def parseCovers (input : String) : Except String SplitCovers := do
  let guards ← (← Lean.Json.parse input).getArr?
  guards.toList.mapM fun guard => do
    let regions ← guard.getArr?
    regions.toList.mapM fun region => do
      let coordinates ← region.getArr?
      coordinates.toList.mapM Lean.Json.getInt?

def checkAll (covers : SplitCovers) : Bool :=
  !covers.isEmpty && covers.all checkSigned

def checkJson (input : String) : Except String (Nat × Bool) :=
  match parseCovers input with
  | .error message => .error message
  | .ok covers => .ok (covers.length, checkAll covers)

/-- Acceptance implies coverage for every guard in the parsed, nonempty input. -/
theorem checkJson_sound {input : String} {count : Nat}
    (accepted : checkJson input = .ok (count, true)) :
    ∃ covers, parseCovers input = .ok covers ∧ covers.length = count ∧ covers ≠ [] ∧
      ∀ cubes ∈ covers, ∀ assignment, Covered assignment (fromSigned cubes) := by
  cases parsed : parseCovers input with
  | error message => simp [checkJson, parsed] at accepted
  | ok covers =>
    have passed : covers.length = count ∧ checkAll covers = true := by
      simpa [checkJson, parsed] using accepted
    obtain ⟨nonempty, allCovered⟩ := Bool.and_eq_true_iff.mp passed.2
    refine ⟨covers, rfl, passed.1, ?_, ?_⟩
    · intro empty
      simp [empty] at nonempty
    · intro cubes membership assignment
      exact checkSigned_sound (List.all_eq_true.mp allCovered cubes membership) assignment

def unitCNF (cube : Cube) : CNF Nat :=
  ⟨(cube.map fun lit => CNF.Clause.unit lit.1 lit.2).toArray⟩

theorem sat_unitCNF {assignment : Nat → Bool} {cube : Cube} (h : Holds assignment cube) :
    CNF.Sat assignment (unitCNF cube) := by
  apply CNF.sat_of_all_mem_sat
  intro clause hc
  simp only [unitCNF, CNF.Internal.mem_iff, List.mem_toArray, List.mem_map] at hc
  obtain ⟨lit, hm, rfl⟩ := hc
  exact CNF.Clause.sat_unit_iff.mpr (h lit hm)

/-- Certified exclusions for the subcubes of an accepted cover imply exclusion of the base. -/
theorem unsat_of_signed_cover {base : CNF Nat} {cubes : List (List Int)}
    (accepted : checkSigned cubes = true)
    (excluded : ∀ cube ∈ fromSigned cubes, CNF.Unsat (base ++ unitCNF cube)) : CNF.Unsat base := by
  apply CNF.unsat_iff_not_sat.mpr
  intro assignment hsat
  obtain ⟨cube, hm, holds⟩ := checkSigned_sound accepted assignment
  exact CNF.unsat_iff_not_sat.mp (excluded cube hm) assignment
    (CNF.sat_append.mpr ⟨hsat, sat_unitCNF holds⟩)

-- The false branch of arc 19 has a single receipt. Its true branch is refined twice.
example : checkSigned [[-19], [19, -55], [19, 55, -77], [19, 55, 77]] = true := by decide
example : checkSigned [[-19], [19, -55], [19, 55, -77]] = false := by decide
example : checkSigned [[-19, 19], [19]] = false := by decide
example : checkSigned [[0], []] = false := by decide
example : checkSigned [[]] = true := by decide

-- Signed cubes used in a complete receipt cover of guard 479 of case p2-01.
def archiveExample : List (List Int) := [
  [-53, -57, -61], [-53, -57, 61], [-53, 57, -61], [-53, 57, 61],
  [53, -57, -61], [53, -57, 61], [53, 57, 61], [-45, 53, 57, -61, -63],
  [-45, 53, 57, -61, 63], [45, 53, 57, -61, -63], [45, 53, 57, -61, 63]]

example : checkSigned archiveExample = true := by decide
example : checkSigned archiveExample.tail = false := by decide

#print axioms checkSigned_sound
#print axioms checkJson_sound
#print axioms unsat_of_signed_cover

end TournamentLRAT.SplitCover

def main (args : List String) : IO UInt32 := do
  match args with
  | [path] =>
    try
      let bytes ← IO.FS.readBinFile path
      let some text := String.fromUTF8? bytes
        | do
          IO.eprintln "s INVALID INPUT: expected UTF-8"
          return 2
      match TournamentLRAT.SplitCover.checkJson text with
      | .ok (count, true) =>
        IO.println s!"s VERIFIED SPLIT COVER {count}"
        return 0
      | .ok (_, false) =>
        IO.eprintln "s REJECTED SPLIT COVER"
        return 1
      | .error message =>
        IO.eprintln s!"s INVALID INPUT: {message}"
        return 2
    catch e =>
      IO.eprintln s!"s INPUT ERROR: {e}"
      return 2
  | _ =>
    IO.eprintln "usage: check-split-cover SPLITS.json"
    return 2
