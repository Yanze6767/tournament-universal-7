import Main
import PlacementAudit
import Std.Sat.CNF.Relabel

/-!
Sound validation of flat DIMACS recipes with LRAT replay. Selector terms
are reconstructed from parsed implication clauses. A universal host
gives a model of every accepted clause, regardless of the selector
numbering. Only full selector heads, fixed units, and selector-to-arc
implications are accepted by this checker.
-/

namespace TournamentLRAT.FlatReceipt

open Std.Sat
open OverlapAudit
open PlacementAudit (Fixed assignmentOf respects placements patternOfCode parseCube pairIndices)

abbrev ArcLiteral := Std.Sat.Literal Arc
abbrev SelectorLiteral := Std.Sat.Literal (Encoding.Atom Arc)

def normalizeTerm (term : Encoding.Placement Arc) : Encoding.Placement Arc :=
  term.mergeSort (fun a b => decide
    ((PlacementAudit.dimacsLiteral a).natAbs ≤ (PlacementAudit.dimacsLiteral b).natAbs))

theorem holds_normalizeTerm {assignment : Arc → Bool} {term : Encoding.Placement Arc} :
    Encoding.PlacementHolds assignment (normalizeTerm term) ↔ Encoding.PlacementHolds assignment term := by
  simp [Encoding.PlacementHolds, normalizeTerm]

def needed (cube : Fixed) (words : List Nat) : List (Encoding.Pattern Arc) :=
  words.map fun w => ((placements (patternOfCode w) cube).map normalizeTerm).eraseDups

theorem needed_present {cube : Fixed} {words : List Nat} {T : Host}
    (hO : oriented T) (hCube : respects T cube) (hU : universalAt7 T) :
    Encoding.PatternsHold (assignmentOf T) (needed cube words) := by
  intro family membership
  obtain ⟨w, _, rfl⟩ := List.mem_map.mp membership
  obtain ⟨_, embedding⟩ := hU (patternOfCode w) (PlacementAudit.patternOfCode_oriented w)
  obtain ⟨term, hTerm, hHolds⟩ := PlacementAudit.complete hO hCube embedding
  refine ⟨normalizeTerm term, ?_, holds_normalizeTerm.mpr hHolds⟩
  exact List.mem_eraseDups.mpr (List.mem_map.mpr ⟨term, hTerm, rfl⟩)

def fixedOK (cube : Fixed) : List SelectorLiteral → Bool
  | [(Sum.inl arc, value)] => cube arc == some value
  | _ => false

def impliesOK : List SelectorLiteral → Bool
  | [(Sum.inr term, false), (Sum.inl arc, value)] => term.contains (arc,value)
  | _ => false

def collectHead : List SelectorLiteral → Option (Encoding.Pattern Arc)
  | [] => some []
  | (Sum.inr term, true) :: tail => (collectHead tail).map (term :: ·)
  | _ => none

def headOK (requirements : List (Encoding.Pattern Arc)) (literals : List SelectorLiteral) : Bool :=
  match collectHead literals with
  | none => false
  | some terms =>
    requirements.any (fun family => (family.length == terms.length) && family.all terms.contains)

theorem member_of_head {literals : List SelectorLiteral} {terms : Encoding.Pattern Arc}
    {term : Encoding.Placement Arc} (h : collectHead literals = some terms)
    (mem : term ∈ terms) : (Sum.inr term, true) ∈ literals := by
  induction literals generalizing terms with
  | nil =>
    simp [collectHead] at h
    subst terms
    simp at mem
  | cons l tail ih =>
    obtain ⟨atom, polarity⟩ := l
    cases atom with
    | inl arc => simp [collectHead] at h
    | inr first =>
      cases polarity with
      | false => simp [collectHead] at h
      | true =>
        cases eq : collectHead tail with
        | none => simp [collectHead, eq] at h
        | some before =>
          have elt : first :: before = terms := by simpa [collectHead, eq] using h
          subst terms
          rcases List.mem_cons.mp mem with rfl | rest
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (ih eq rest)

def literalModel (T : Host) (literals : List SelectorLiteral) : Prop :=
  ∃ l ∈ literals, Encoding.extendAssignment (assignmentOf T) l.1 = l.2

theorem fixedOK_sound {cube : Fixed} {T : Host} (hCube : respects T cube)
    {literals : List SelectorLiteral} (h : fixedOK cube literals = true) : literalModel T literals := by
  cases literals with
  | nil => simp [fixedOK] at h
  | cons l tail =>
    obtain ⟨atom, polarity⟩ := l
    cases atom with
    | inl arc =>
      cases tail with
      | nil =>
        have hc : cube arc = some polarity := by simpa [fixedOK] using h
        exact ⟨_, List.mem_cons_self, hCube _ _ hc⟩
      | cons extra rest => simp [fixedOK] at h
    | inr term =>
      cases tail <;> simp [fixedOK] at h

theorem impliesOK_sound (T : Host) {literals : List SelectorLiteral}
    (h : impliesOK literals = true) : literalModel T literals := by
  cases literals with
  | nil => simp [impliesOK] at h
  | cons first rest =>
    cases rest with
    | nil => simp [impliesOK] at h
    | cons second tail =>
      cases tail with
      | cons a b => simp [impliesOK] at h
      | nil =>
        obtain ⟨selector, sign⟩ := first
        obtain ⟨literal, polarity⟩ := second
        cases selector with
        | inl a => simp [impliesOK] at h
        | inr term =>
          cases literal with
          | inr t => simp [impliesOK] at h
          | inl arc =>
            cases sign with
            | true => simp [impliesOK] at h
            | false =>
              have mem : (arc, polarity) ∈ term := by simpa [impliesOK] using h
              by_cases chosen : Encoding.extendAssignment (assignmentOf T) (Sum.inr term) = true
              · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self,
                  (Encoding.selector_true_iff _ term).mp chosen _ mem⟩
              · exact ⟨_, List.mem_cons_self, by simpa using chosen⟩

theorem headOK_sound {T : Host} {requirements : List (Encoding.Pattern Arc)}
    (fulfills : Encoding.PatternsHold (assignmentOf T) requirements)
    {literals : List SelectorLiteral} (h : headOK requirements literals = true) :
    literalModel T literals := by
  cases got : collectHead literals with
  | none => simp [headOK, got] at h
  | some terms =>
    have accepted : (requirements.any
        (fun family => (family.length == terms.length) && family.all terms.contains)) = true := by
      simpa [headOK, got] using h
    obtain ⟨family, mem, incl⟩ := List.any_eq_true.mp accepted
    obtain ⟨term, termMem, termHolds⟩ := fulfills family mem
    have coverage := List.all_eq_true.mp ((Bool.and_eq_true_iff).mp incl).2 _ termMem
    have hit := member_of_head got (List.contains_iff_mem.mp coverage)
    exact ⟨(Sum.inr term, true), hit, (Encoding.selector_true_iff _ term).mpr termHolds⟩

def allowedClause (cube : Fixed) (requirements : List (Encoding.Pattern Arc))
    (literals : List SelectorLiteral) : Bool :=
  fixedOK cube literals || impliesOK literals || headOK requirements literals

theorem allowedClause_sound {cube : Fixed} {requirements : List (Encoding.Pattern Arc)}
    {T : Host} (hCube : respects T cube)
    (fulfills : Encoding.PatternsHold (assignmentOf T) requirements)
    {literals : List SelectorLiteral} (h : allowedClause cube requirements literals = true) :
    literalModel T literals := by
  simp only [allowedClause, Bool.or_eq_true] at h
  rcases h with (fixed | implication) | head
  · exact fixedOK_sound hCube fixed
  · exact impliesOK_sound T implication
  · exact headOK_sound fulfills head

abbrev Terms := Std.HashMap Nat (Encoding.Placement Arc)

def hostArcs : Array Arc := (pairIndices 13).toArray

def gather (f : CNF Nat) : Terms := Id.run do
  let mut table : Terms := {}
  for clause in f.clauses do
    if let [(sel, false), (atom, sign)] := clause.literals then
      if sel ≥ hostArcs.size then
        if let some arc := hostArcs[atom]? then
          table := table.insert sel ((arc,sign) :: table.getD sel [])
  let mut sorted : Terms := {}
  for (sel, term) in table do
    sorted := sorted.insert sel (normalizeTerm term)
  return sorted

def liftAtom (terms : Terms) (id : Nat) : Option (Encoding.Atom Arc) :=
  match hostArcs[id]? with
  | some arc => some (Sum.inl arc)
  | none => terms[id]?.map Sum.inr

def atomFor (terms : Terms) (id : Nat) : Encoding.Atom Arc :=
  (liftAtom terms id).getD (Sum.inl (0,1))

def verifyFormula (cube : Fixed) (words : List Nat) (cnf : CNF Nat) : Bool :=
  let terms := gather cnf
  let requirements := needed cube words
  cnf.clauses.toList.all fun c =>
    c.literals.all (fun l => (liftAtom terms l.1).isSome) &&
    allowedClause cube requirements (c.relabel (atomFor terms)).literals

theorem verifyFormula_sound {cube : Fixed} {words : List Nat} {cnf : CNF Nat}
    (verified : verifyFormula cube words cnf = true) {T : Host} (hO : oriented T)
    (hCube : respects T cube) (hU : universalAt7 T) :
    CNF.Sat (Encoding.extendAssignment (assignmentOf T) ∘ atomFor (gather cnf)) cnf := by
  apply CNF.sat_of_all_mem_sat
  intro c membership
  have mem : c ∈ cnf.clauses.toList := by simpa [CNF.Internal.mem_iff] using membership
  have clauseOK := (Bool.and_eq_true_iff).mp (List.all_eq_true.mp verified c mem)
  obtain ⟨⟨l, b⟩, hmem, ht⟩ := allowedClause_sound hCube (needed_present hO hCube hU) clauseOK.2
  rw [CNF.Clause.literals_relabel, List.mem_map] at hmem
  obtain ⟨⟨id, value⟩, original, e⟩ := hmem
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
  rw [CNF.Clause.sat_def, CNF.Clause.eval, List.any_eq_true]
  exact ⟨(id, value), original, beq_iff_eq.mpr ht⟩

def checkFlat (cubeWord : String) (words : List Nat) (dimacs lrat : ByteArray) : Except String Bool :=
  match parseCube cubeWord with
  | none => .error "invalid template word"
  | some cube =>
    match parseDimacs dimacs with
    | .error e => .error e
    | .ok cnf =>
      if verifyFormula cube words cnf then checkBytes dimacs lrat
      else .error "unsupported or unproved clause in flat recipe"

theorem checkFlat_sound {cubeWord : String} {words : List Nat} {dimacs lrat : ByteArray}
    (accepted : checkFlat cubeWord words dimacs lrat = .ok true) :
    ∃ cube, parseCube cubeWord = some cube ∧
      ∀ T, oriented T → respects T cube → ¬ universalAt7 T := by
  cases parsedCube : parseCube cubeWord with
  | none => simp [checkFlat, parsedCube] at accepted
  | some cube =>
    cases parsed : parseDimacs dimacs with
    | error message => simp [checkFlat, parsedCube, parsed] at accepted
    | ok cnf =>
      cases valid : verifyFormula cube words cnf with
      | false => simp [checkFlat, parsedCube, parsed, valid] at accepted
      | true =>
        have check : checkBytes dimacs lrat = .ok true := by
          simpa [checkFlat, parsedCube, parsed, valid] using accepted
        obtain ⟨actual, known, unsat⟩ := checkBytes_sound check
        have e : actual = cnf := Except.ok.inj (known.symm.trans parsed)
        subst actual
        refine ⟨cube, rfl, fun T hO hCube hU => ?_⟩
        exact CNF.unsat_iff_not_sat.mp unsat _ (verifyFormula_sound valid hO hCube hU)

#print axioms verifyFormula_sound
#print axioms checkFlat_sound

end TournamentLRAT.FlatReceipt
