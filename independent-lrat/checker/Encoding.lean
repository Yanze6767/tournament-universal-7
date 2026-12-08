import Std.Sat.CNF.Unit

open Std.Sat

namespace TournamentLRAT.Encoding

abbrev Placement (α : Type) := List (Literal α)
abbrev Pattern (α : Type) := List (Placement α)
abbrev Atom (α : Type) := α ⊕ Placement α

def PlacementHolds (assignment : α → Bool) (term : Placement α) : Prop :=
  ∀ lit ∈ term, assignment lit.1 = lit.2

def PatternsHold (assignment : α → Bool) (patterns : List (Pattern α)) : Prop :=
  ∀ pattern ∈ patterns, ∃ term ∈ pattern, PlacementHolds assignment term

def selectorHead (pattern : Pattern α) : CNF.Clause (Atom α) :=
  CNF.Clause.ofLiterals (pattern.map fun term => (Sum.inr term, true))

def selectorImplies (term : Placement α) (lit : Literal α) : CNF.Clause (Atom α) :=
  CNF.Clause.ofLiterals [(Sum.inr term, false), (Sum.inl lit.1, lit.2)]

/--
Add one positive disjunction of selectors for each pattern and the clauses
¬selector ∨ literal for all literals required by each selected placement.
The disjoint sum makes auxiliary variables fresh. Identical terms may share
their selector, since they have the same truth value under every assignment.
-/
def selectorCNF (patterns : List (Pattern α)) : CNF (Atom α) :=
  ⟨(patterns.flatMap fun pattern =>
    (pattern.flatMap fun term => term.map (selectorImplies term)) ++ [selectorHead pattern]).toArray⟩

def extendAssignment (assignment : α → Bool) : Atom α → Bool :=
  Sum.elim assignment (fun term => term.all fun lit => assignment lit.1 == lit.2)

theorem selector_true_iff (assignment : α → Bool) (term : Placement α) :
    extendAssignment assignment (.inr term) = true ↔ PlacementHolds assignment term := by
  simp [extendAssignment, PlacementHolds]

theorem sat_selectorHead_iff {valuation : Atom α → Bool} (pattern : Pattern α) :
    CNF.Clause.Sat valuation (selectorHead pattern) ↔
      ∃ term ∈ pattern, valuation (.inr term) = true := by
  simp [selectorHead, CNF.Clause.sat_def, CNF.Clause.eval, List.any_map, List.any_eq_true]

theorem sat_selectorImplies_iff {valuation : Atom α → Bool}
    (term : Placement α) (lit : Literal α) :
    CNF.Clause.Sat valuation (selectorImplies term lit) ↔
      (valuation (.inr term) = true → valuation (.inl lit.1) = lit.2) := by
  cases h : valuation (.inr term) <;>
    simp [selectorImplies, CNF.Clause.sat_def, CNF.Clause.eval, h]

theorem mem_selectorCNF {patterns : List (Pattern α)} {clause : CNF.Clause (Atom α)} :
    clause ∈ selectorCNF patterns ↔
      ∃ pattern ∈ patterns,
        (∃ term ∈ pattern, ∃ lit ∈ term, selectorImplies term lit = clause) ∨
        clause = selectorHead pattern := by
  simp [selectorCNF, CNF.Internal.mem_iff]

/-- Every host assignment meeting the selected pattern requirements extends to the CNF. -/
theorem sat_selectorCNF {assignment : α → Bool} {patterns : List (Pattern α)}
    (holds : PatternsHold assignment patterns) :
    CNF.Sat (extendAssignment assignment) (selectorCNF patterns) := by
  apply CNF.sat_of_all_mem_sat
  intro clause membership
  obtain ⟨pattern, hp, hin⟩ := mem_selectorCNF.mp membership
  rcases hin with ⟨term, _, lit, hl, rfl⟩ | rfl
  · apply (sat_selectorImplies_iff term lit).mpr
    intro selected
    exact (selector_true_iff assignment term).mp selected lit hl
  · obtain ⟨term, ht, present⟩ := holds pattern hp
    exact (sat_selectorHead_iff pattern).mpr
      ⟨term, ht, (selector_true_iff assignment term).mpr present⟩

/-- Conversely, a satisfying valuation gives a placement for each pattern. -/
theorem patterns_of_sat {valuation : Atom α → Bool} {patterns : List (Pattern α)}
    (hsat : CNF.Sat valuation (selectorCNF patterns)) :
    PatternsHold (valuation ∘ Sum.inl) patterns := by
  intro pattern hp
  have head := CNF.sat_of_mem hsat
    (mem_selectorCNF.mpr ⟨pattern, hp, Or.inr rfl⟩)
  obtain ⟨term, ht, selected⟩ := (sat_selectorHead_iff pattern).mp head
  refine ⟨term, ht, ?_⟩
  intro lit hl
  have himp := CNF.sat_of_mem hsat
    (mem_selectorCNF.mpr ⟨pattern, hp, Or.inl ⟨term, ht, lit, hl, rfl⟩⟩)
  exact (sat_selectorImplies_iff term lit).mp himp selected

/-- An UNSAT result rules out a host satisfying both its fixed arcs and all selected patterns. -/
theorem no_host_of_unsat {base : CNF α} {patterns : List (Pattern α)}
    (certificate : CNF.Unsat (base.relabel Sum.inl ++ selectorCNF patterns)) :
    ∀ assignment, CNF.Sat assignment base → ¬ PatternsHold assignment patterns := by
  intro assignment fixed present
  have baseSat : CNF.Sat (extendAssignment assignment) (base.relabel Sum.inl) :=
    CNF.sat_relabel (by simpa [extendAssignment] using fixed)
  have combined := CNF.sat_append.mpr ⟨baseSat, sat_selectorCNF present⟩
  exact CNF.unsat_iff_not_sat.mp certificate _ combined

/-- The union of both polarities of one variable covers all assignments. -/
theorem unsat_of_both_branches {f : CNF α} {atom : α}
    (whenFalse : CNF.Unsat (f.add (.unit atom false)))
    (whenTrue : CNF.Unsat (f.add (.unit atom true))) : CNF.Unsat f := by
  apply CNF.unsat_iff_not_sat.mpr
  intro assignment fsat
  cases direction : assignment atom
  · exact (CNF.unsat_iff_not_sat.mp whenFalse assignment)
      (CNF.sat_add.mpr ⟨CNF.Clause.sat_unit_iff.mpr direction, fsat⟩)
  · exact (CNF.unsat_iff_not_sat.mp whenTrue assignment)
      (CNF.sat_add.mpr ⟨CNF.Clause.sat_unit_iff.mpr direction, fsat⟩)

inductive BranchTree (α : Type)
  | leaf
  | fork (atom : α) (whenFalse whenTrue : BranchTree α)

/-- Require an UNSAT result for every leaf of an arbitrary complete binary split tree. -/
def LeavesUnsat : BranchTree α → CNF α → Prop
  | .leaf, f => CNF.Unsat f
  | .fork atom whenFalse whenTrue, f =>
    LeavesUnsat whenFalse (f.add (.unit atom false)) ∧ LeavesUnsat whenTrue (f.add (.unit atom true))

theorem unsat_of_leaves (tree : BranchTree α) (f : CNF α) :
    LeavesUnsat tree f → CNF.Unsat f := by
  induction tree generalizing f with
  | leaf => exact id
  | fork atom whenFalse whenTrue falseIH trueIH =>
    rintro ⟨left, right⟩
    exact unsat_of_both_branches (falseIH _ left) (trueIH _ right)

def Compatible (term witness : Placement α) : Prop :=
  ∀ lit ∈ term, lit.negate ∉ witness

def HasSupport (term : Placement α) (guards : List (Pattern α)) : Prop :=
  ∀ guard ∈ guards, ∃ witness ∈ guard, Compatible term witness

/-- Two realized placements have no pair of opposite literals. -/
theorem compatible_of_holds {assignment : α → Bool} {term witness : Placement α}
    (ht : PlacementHolds assignment term) (hw : PlacementHolds assignment witness) :
    Compatible term witness := by
  intro lit hmem hnegative
  have forward := ht lit hmem
  have backward := hw lit.negate hnegative
  simp [Literal.negate, forward] at backward

/-- A placement realized by a model cannot be removed by pairwise support pruning. -/
theorem has_support_of_holds {assignment : α → Bool} {term : Placement α}
    {guards : List (Pattern α)} (ht : PlacementHolds assignment term)
    (hg : PatternsHold assignment guards) : HasSupport term guards := by
  intro guard membership
  obtain ⟨witness, hw, present⟩ := hg guard membership
  exact ⟨witness, hw, compatible_of_holds ht present⟩

theorem retained_witness {assignment : α → Bool} {pattern : Pattern α}
    {guards : List (Pattern α)} (required : ∃ term ∈ pattern, PlacementHolds assignment term)
    (hg : PatternsHold assignment guards) :
    ∃ term ∈ pattern, HasSupport term guards ∧ PlacementHolds assignment term := by
  obtain ⟨term, membership, ht⟩ := required
  exact ⟨term, membership, has_support_of_holds ht hg, ht⟩

def placementFacts (term : Placement α) : CNF α :=
  ⟨(term.map fun lit => CNF.Clause.unit lit.1 lit.2).toArray⟩

theorem sat_placementFacts_iff (assignment : α → Bool) (term : Placement α) :
    CNF.Sat assignment (placementFacts term) ↔ PlacementHolds assignment term := by
  rw [CNF.sat_iff_all_mem_sat]
  simp only [placementFacts, CNF.Internal.mem_iff, List.mem_toArray, List.mem_map]
  constructor
  · intro satisfied lit membership
    exact CNF.Clause.sat_unit_iff.mp (satisfied _ ⟨lit, membership, rfl⟩)
  · rintro holds _ ⟨lit, membership, rfl⟩
    exact CNF.Clause.sat_unit_iff.mpr (holds lit membership)

/-- Every model meeting the mandatory guard lies in some placement subcase. -/
theorem no_host_with_guard {base : CNF α} {guard : Pattern α}
    (excluded : ∀ term ∈ guard, CNF.Unsat (base ++ placementFacts term)) :
    ∀ assignment, CNF.Sat assignment base → ¬ (∃ term ∈ guard, PlacementHolds assignment term) := by
  intro assignment baseSat existsGuard
  obtain ⟨term, membership, valid⟩ := existsGuard
  exact CNF.unsat_iff_not_sat.mp (excluded term membership) assignment
    (CNF.sat_append.mpr ⟨baseSat, (sat_placementFacts_iff assignment term).mpr valid⟩)

theorem placement_holds_cons (assignment : α → Bool) (lit : Literal α) (term : Placement α) :
    PlacementHolds assignment (lit :: term) ↔
      (assignment lit.1 = lit.2 ∧ PlacementHolds assignment term) := by
  simp only [PlacementHolds, List.mem_cons]
  constructor
  · intro holds
    exact ⟨holds lit (Or.inl rfl), fun item hin => holds item (Or.inr hin)⟩
  · rintro ⟨next, rest⟩ item (rfl | hin)
    · exact next
    · exact rest item hin

/-- Grouping terms by their first literal preserves the placement union. -/
theorem factored_placement_iff (assignment : α → Bool) (groups : List (Literal α × Pattern α)) :
    (∃ term ∈ groups.flatMap (fun group => group.2.map (group.1 :: ·)), PlacementHolds assignment term) ↔
      ∃ group ∈ groups, assignment group.1.1 = group.1.2 ∧
        ∃ tail ∈ group.2, PlacementHolds assignment tail := by
  constructor
  · rintro ⟨term, hmem, ht⟩
    obtain ⟨group, hg, hmember⟩ := List.mem_flatMap.mp hmem
    obtain ⟨tail, htail, rfl⟩ := List.mem_map.mp hmember
    obtain ⟨head, suffix⟩ := (placement_holds_cons _ _ _).mp ht
    exact ⟨group, hg, head, tail, htail, suffix⟩
  · rintro ⟨group, hg, head, tail, htail, suffix⟩
    refine ⟨group.1 :: tail, List.mem_flatMap.mpr ⟨group, hg, List.mem_map.mpr ⟨tail, htail, rfl⟩⟩, ?_⟩
    exact (placement_holds_cons _ _ _).mpr ⟨head, suffix⟩

/-- A clause that shares a literal with every placement follows from the pattern. -/
theorem sat_arc_clause_of_pattern {assignment : α → Bool} {pattern : Pattern α}
    {literals : List (Literal α)}
    (hits : ∀ term ∈ pattern, ∃ lit ∈ literals, lit ∈ term)
    (present : ∃ term ∈ pattern, PlacementHolds assignment term) :
    CNF.Clause.Sat assignment (CNF.Clause.ofLiterals literals) := by
  obtain ⟨term, membership, holds⟩ := present
  obtain ⟨lit, inClause, inPlacement⟩ := hits term membership
  simpa [CNF.Clause.sat_def, CNF.Clause.eval, List.any_eq_true] using
    (show ∃ item ∈ literals, assignment item.1 = item.2 from
      ⟨lit, inClause, holds lit inPlacement⟩)

/-- Prefix-gating a clause by a selector is precisely implication by that selector. -/
theorem sat_guarded_clause_iff {assignment : α → Bool} (clause : CNF.Clause α) (gate : α) :
    CNF.Clause.Sat assignment (clause.add gate false) ↔
      (assignment gate = true → CNF.Clause.Sat assignment clause) := by
  cases h : assignment gate <;> simp [h]

#print axioms sat_selectorCNF
#print axioms no_host_of_unsat
#print axioms unsat_of_leaves
#print axioms retained_witness
#print axioms no_host_with_guard
#print axioms factored_placement_iff
#print axioms sat_arc_clause_of_pattern

end TournamentLRAT.Encoding
