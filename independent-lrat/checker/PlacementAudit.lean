import Encoding
import OverlapAudit

/-!
A sparse embedding enumerator for a seven-vertex pattern in a partially
oriented thirteen-vertex host. Theorems connect its output literals to
the Boolean host model and the LRAT encoding's placement semantics.
-/

namespace TournamentLRAT.PlacementAudit

open OverlapAudit

abbrev RoleAssignment := Vertex × HostVertex
abbrev Fixed := Arc → Option Bool
abbrev Pattern := Vertex → Vertex → Bool
abbrev Literal := Std.Sat.Literal Arc
abbrev Placement := Encoding.Placement Arc

def assignmentOf (T : Host) (arc : Arc) : Bool := T arc.1 arc.2

def respects (T : Host) (cube : Fixed) : Prop :=
  ∀ arc value, cube arc = some value → assignmentOf T arc = value

def signedArc (i j : HostVertex) (direction : Bool) : Literal :=
  if i.val < j.val then ((i,j), direction) else ((j,i), !direction)

def isCompatible (cube : Fixed) (literal : Literal) : Bool :=
  match cube literal.1 with
  | none => true
  | some value => value == literal.2

def present (T : Host) (literal : Literal) : Prop :=
  assignmentOf T literal.1 = literal.2

theorem signedArc_iff {T : Host} (hT : oriented T) {i j : HostVertex}
    (different : i ≠ j) (b : Bool) :
    present T (signedArc i j b) ↔ T i j = b := by
  unfold signedArc present assignmentOf
  split
  · rfl
  · rw [hT i j different]
    cases T j i <;> cases b <;> simp

theorem present_compatible {T : Host} {cube : Fixed} (h : respects T cube)
    {literal : Literal} (presentLit : present T literal) : isCompatible cube literal = true := by
  cases hc : cube literal.1 with
  | none => simp [isCompatible, hc]
  | some value =>
    have known := h literal.1 value hc
    have eq := known.symm.trans presentLit
    simp [isCompatible, hc, eq]

theorem present_of_fixed {T : Host} {cube : Fixed} (h : respects T cube)
    {literal : Literal} {value : Bool} (hc : cube literal.1 = some value)
    (ok : isCompatible cube literal = true) : present T literal := by
  simp [isCompatible, hc] at ok
  exact (h _ _ hc).trans ok

def entryLiteral (P : Pattern) (a b : RoleAssignment) : Literal :=
  signedArc a.2 b.2 (P a.1 b.1)

def entryFits (P : Pattern) (cube : Fixed) (a b : RoleAssignment) : Bool :=
  !(a.2 == b.2) && isCompatible cube (entryLiteral P a b)

/-- Enumerate injections backwards along the role list. Extend only if the
candidate host vertex is fresh and agrees with every fixed arc to the tail. -/
def enumerate (P : Pattern) (cube : Fixed) : List Vertex → List (List RoleAssignment)
  | [] => [[]]
  | role :: roles =>
    let tails := enumerate P cube roles
    tails.flatMap fun tail =>
      ((List.finRange 13).filter fun v => tail.all (entryFits P cube (role,v))).map
        fun v => (role,v) :: tail

def admissible (P : Pattern) (cube : Fixed) (roles : List Vertex)
    (row : List RoleAssignment) : Prop :=
  row.map Prod.fst = roles ∧ row.Pairwise (fun a b => entryFits P cube a b = true)

theorem enumeration_complete {P : Pattern} {cube : Fixed} {roles : List Vertex}
    {row : List RoleAssignment} :
    admissible P cube roles row → row ∈ enumerate P cube roles := by
  induction roles generalizing row with
  | nil =>
    intro h
    cases row with
    | nil => simp [enumerate]
    | cons a tail => simp [admissible] at h
  | cons role roles ih =>
    intro ⟨hRoles, hPair⟩
    cases row with
    | nil => simp at hRoles
    | cons a tail =>
      have h := List.cons.inj (List.map_cons ▸ hRoles)
      have hRole : a.1 = role := h.1
      obtain ⟨hHead, hTail⟩ := List.pairwise_cons.mp hPair
      rw [enumerate]
      refine List.mem_flatMap.mpr ⟨tail, ih ⟨h.2, hTail⟩, ?_⟩
      apply List.mem_map.mpr
      refine ⟨a.2, List.mem_filter.mpr ⟨List.mem_finRange a.2, ?_⟩, ?_⟩
      · exact List.all_eq_true.mpr (hRole ▸ hHead)
      · have eq : (role,a.2) = a := Prod.ext hRole.symm rfl
        simp [eq]

theorem enumeration_sound {P : Pattern} {cube : Fixed} {roles : List Vertex}
    {row : List RoleAssignment} : row ∈ enumerate P cube roles → admissible P cube roles row := by
  induction roles generalizing row with
  | nil =>
    simp [enumerate]
    intro empty
    subst row
    simp [admissible]
  | cons role roles ih =>
    rw [enumerate]
    intro h
    obtain ⟨tail, hTail, hImage⟩ := List.mem_flatMap.mp h
    obtain ⟨v, hFits, rfl⟩ := List.mem_map.mp hImage
    obtain ⟨hRoles,hPairs⟩ := ih hTail
    refine ⟨by simp [hRoles], List.pairwise_cons.mpr ⟨?_, hPairs⟩⟩
    exact List.all_eq_true.mp (List.mem_filter.mp hFits).2

theorem enumeration_iff {P : Pattern} {cube : Fixed} {roles : List Vertex}
    {row : List RoleAssignment} : row ∈ enumerate P cube roles ↔ admissible P cube roles row :=
  ⟨enumeration_sound, enumeration_complete⟩

def demands (P : Pattern) : List RoleAssignment → Placement
  | [] => []
  | a :: tail => tail.map (entryLiteral P a) ++ demands P tail

theorem demands_iff {P : Pattern} {row : List RoleAssignment} {Q : Literal → Prop} :
    (∀ l ∈ demands P row, Q l) ↔ row.Pairwise (fun a b => Q (entryLiteral P a b)) := by
  induction row with
  | nil => simp [demands]
  | cons a tail ih =>
    rw [demands, List.pairwise_cons, ← ih]
    constructor
    · intro h
      exact ⟨fun b hb => h _ (List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨b, hb, rfl⟩))),
        fun l hl => h _ (List.mem_append.mpr (Or.inr hl))⟩
    · rintro ⟨hRow, hTail⟩ l h
      rcases List.mem_append.mp h with hl | hl
      · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hl
        exact hRow b hb
      · exact hTail l hl

def freeDemands (P : Pattern) (cube : Fixed) (row : List RoleAssignment) : Placement :=
  (demands P row).filter (fun l => (cube l.1).isNone)

def placements (P : Pattern) (cube : Fixed) : List Placement :=
  (enumerate P cube vertices).map (freeDemands P cube)

theorem demands_present_of_free {P : Pattern} {cube : Fixed} {row : List RoleAssignment}
    {T : Host} (hCube : respects T cube)
    (fitting : row.Pairwise (fun a b => entryFits P cube a b = true))
    (freeOK : Encoding.PlacementHolds (assignmentOf T) (freeDemands P cube row)) :
    ∀ l ∈ demands P row, present T l := by
  have compatible : ∀ l ∈ demands P row, isCompatible cube l = true := by
    refine demands_iff.mpr (List.Pairwise.imp ?_ fitting)
    intro a b hb
    simp only [entryFits, Bool.and_eq_true] at hb
    exact hb.2
  intro l hl
  cases hc : cube l.1 with
  | none => exact freeOK l (List.mem_filter.mpr ⟨hl, by simp [hc]⟩)
  | some b => exact present_of_fixed hCube hc (compatible l hl)

theorem complete {P : Pattern} {cube : Fixed} {T : Host}
    (hT : oriented T) (hCube : respects T cube)
    {labels : Vertex → HostVertex} (embeds : AnchorEmbedding P T labels) :
    ∃ term ∈ placements P cube, Encoding.PlacementHolds (assignmentOf T) term := by
  let row := vertices.map (fun v => (v, labels v))
  have hRole : row.map Prod.fst = vertices := by
    simp [row, List.map_map, Function.comp_def]
  have actual : row.Pairwise (fun a b =>
      a.2 ≠ b.2 ∧ T a.2 b.2 = P a.1 b.1) := by
    dsimp [row]
    rw [List.pairwise_map]
    exact List.Pairwise.imp (fun h => ⟨fun e => h (embeds.1 e), embeds.2 _ _ h⟩)
      (List.nodup_finRange 7)
  have facts : row.Pairwise (fun a b => present T (entryLiteral P a b)) := by
    refine List.Pairwise.imp ?_ actual
    exact fun h => (signedArc_iff hT h.1 _).mpr h.2
  have hFits : row.Pairwise (fun a b => entryFits P cube a b = true) := by
    refine List.Pairwise.imp ?_ actual
    intro a b h
    have valid := (signedArc_iff hT h.1 _).mpr h.2
    have fixed := present_compatible hCube valid
    simp [entryFits, entryLiteral, h.1, fixed]
  refine ⟨freeDemands P cube row, List.mem_map.mpr ⟨row, enumeration_complete ⟨hRole,hFits⟩, rfl⟩, ?_⟩
  intro literal mem
  exact (demands_iff.mpr facts) literal (List.mem_filter.mp mem).1

theorem pairwise_either {α : Type} {R : α → α → Prop} {xs : List α}
    (pairwise : xs.Pairwise R) {a b : α} (ha : a ∈ xs) (hb : b ∈ xs) (different : a ≠ b) :
    R a b ∨ R b a := by
  induction xs with
  | nil => simp at ha
  | cons x xs ih =>
    obtain ⟨now, before⟩ := List.pairwise_cons.mp pairwise
    rcases List.mem_cons.mp ha with hHead | hTail
    · subst a
      rcases List.mem_cons.mp hb with hHead' | hTail'
      · exact False.elim (different hHead'.symm)
      · exact Or.inl (now b hTail')
    · rcases List.mem_cons.mp hb with hHead' | hTail'
      · subst b
        exact Or.inr (now a hTail)
      · exact ih before hTail hTail'

theorem embedding_of_row {P : Pattern} {T : Host} {row : List RoleAssignment}
    (hT : oriented T) (hP : orientedPattern P) (roles : row.map Prod.fst = vertices)
    (actual : row.Pairwise (fun a b => a.2 ≠ b.2 ∧ T a.2 b.2 = P a.1 b.1)) :
    ∃ labels : Vertex → HostVertex, AnchorEmbedding P T labels := by
  classical
  have every (role : Vertex) : ∃ v : HostVertex, (role,v) ∈ row := by
    have h : role ∈ row.map Prod.fst := roles ▸ List.mem_finRange _
    obtain ⟨⟨u,v⟩, hu, rfl⟩ := List.mem_map.mp h
    exact ⟨v, hu⟩
  let labels (role : Vertex) : HostVertex := Classical.choose (every role)
  have occurs (role : Vertex) : (role, labels role) ∈ row := Classical.choose_spec (every role)
  have either {i j : Vertex} (hne : i ≠ j) :
      (labels i ≠ labels j ∧ T (labels i) (labels j) = P i j) ∨
      (labels j ≠ labels i ∧ T (labels j) (labels i) = P j i) :=
    pairwise_either actual (occurs i) (occurs j) (fun h => hne (Prod.mk.inj h).1)
  refine ⟨labels, ?_, ?_⟩
  · intro i j h
    by_cases hRole : i = j
    · exact hRole
    · rcases either hRole with left | right
      · exact False.elim (left.1 h)
      · exact False.elim (right.1 h.symm)
  · intro i j h
    rcases either h with left | right
    · exact left.2
    · rw [hT _ _ right.1.symm, hP _ _ h, right.2]

theorem sound {P : Pattern} {cube : Fixed} {T : Host}
    (hT : oriented T) (hP : orientedPattern P) (hCube : respects T cube)
    {term : Placement} (hTerm : term ∈ placements P cube)
    (hSat : Encoding.PlacementHolds (assignmentOf T) term) :
    ∃ labels : Vertex → HostVertex, AnchorEmbedding P T labels := by
  obtain ⟨row, hRow, rfl⟩ := List.mem_map.mp hTerm
  obtain ⟨roles, fitted⟩ := enumeration_sound hRow
  have full := demands_present_of_free hCube fitted hSat
  have facts := demands_iff.mp full
  have concat := List.Pairwise.and fitted facts
  apply embedding_of_row hT hP roles
  refine List.Pairwise.imp ?_ concat
  intro a b ⟨hFit, hArc⟩
  have diff : a.2 ≠ b.2 := by
    simp only [entryFits, Bool.and_eq_true] at hFit
    simpa using hFit.1
  exact ⟨diff, (signedArc_iff hT diff _).mp hArc⟩

theorem placements_exact {P : Pattern} {cube : Fixed} {T : Host}
    (hT : oriented T) (hP : orientedPattern P) (hCube : respects T cube) :
    (∃ labels : Vertex → HostVertex, AnchorEmbedding P T labels) ↔
      ∃ term ∈ placements P cube, Encoding.PlacementHolds (assignmentOf T) term := by
  constructor
  · rintro ⟨_, embeds⟩
    exact complete hT hCube embeds
  · rintro ⟨_, hTerm, hSat⟩
    exact sound hT hP hCube hTerm hSat

def pairIndices (n : Nat) : List (Fin n × Fin n) :=
  (List.finRange n).flatMap (fun i =>
    ((List.finRange n).filter (fun j => decide (i.val < j.val))).map (fun j => (i,j)))

def arcIndex (n i j : Nat) : Nat := i * (2 * n - i - 1) / 2 + (j - i - 1)

theorem index13_lexicographic :
    (pairIndices 13).map (fun (i,j) => arcIndex 13 i.val j.val) = List.range 78 := by decide

theorem index7_lexicographic :
    (pairIndices 7).map (fun (i,j) => arcIndex 7 i.val j.val) = List.range 21 := by decide

def readFixed (chars : Array Char) (arc : Arc) : Option Bool :=
  if arc.1.val < arc.2.val then
    match chars[arcIndex 13 arc.1.val arc.2.val]? with
    | some '0' => some false
    | some '1' => some true
    | _ => none
  else none

/-- Read the exact lexicographic bit order used by the DIMACS generator. -/
def parseCube (word : String) : Option Fixed :=
  let chars := word.toList.toArray
  if chars.size == 78 && chars.all (fun c => c == '0' || c == '1' || c == '?') then
    some (readFixed chars)
  else none

def patternOfCode (word : Nat) (i j : Vertex) : Bool :=
  if i.val < j.val then word.testBit (arcIndex 7 i.val j.val)
  else if j.val < i.val then !(word.testBit (arcIndex 7 j.val i.val))
  else false

theorem patternOfCode_oriented (word : Nat) : orientedPattern (patternOfCode word) := by
  intro i j h
  have diff : i.val ≠ j.val := fun e => h (Fin.ext e)
  by_cases before : i.val < j.val
  · have after : ¬ j.val < i.val := by omega
    simp [patternOfCode, before, after]
  · have after : j.val < i.val := by omega
    simp [patternOfCode, before, after]

def fixedLiterals (cube : Fixed) : Placement :=
  (pairIndices 13).filterMap (fun arc => (cube arc).map (fun v => (arc,v)))

def fixedCNF (cube : Fixed) : Std.Sat.CNF Arc := Encoding.placementFacts (fixedLiterals cube)

theorem fixedCNF_sat {cube : Fixed} {T : Host} (h : respects T cube) :
    Std.Sat.CNF.Sat (assignmentOf T) (fixedCNF cube) := by
  apply (Encoding.sat_placementFacts_iff _ _).mpr
  intro lit inside
  obtain ⟨a, _, matchLiteral⟩ := List.mem_filterMap.mp inside
  cases eq : cube a with
  | none => simp [eq] at matchLiteral
  | some b =>
    have e : (a,b) = lit := by simpa [eq] using matchLiteral
    subst lit
    exact h a b eq

def generatedCNF (cube : Fixed) (required : List Pattern) :
    Std.Sat.CNF (Encoding.Atom Arc) :=
  (fixedCNF cube).relabel Sum.inl ++ Encoding.selectorCNF (required.map (fun p => placements p cube))

theorem universal_satisfies_generatedCNF {cube : Fixed} {T : Host} (hT : oriented T)
    (hU : universalAt7 T) (hCube : respects T cube) {required : List Pattern}
    (hRequired : ∀ p ∈ required, orientedPattern p) :
    Std.Sat.CNF.Sat (Encoding.extendAssignment (assignmentOf T)) (generatedCNF cube required) := by
  apply Std.Sat.CNF.sat_append.mpr
  constructor
  · exact Std.Sat.CNF.sat_relabel (by simpa [Encoding.extendAssignment] using fixedCNF_sat hCube)
  · apply Encoding.sat_selectorCNF
    intro terms hTerms
    obtain ⟨pattern, membership, rfl⟩ := List.mem_map.mp hTerms
    obtain ⟨_, embedding⟩ := hU pattern (hRequired pattern membership)
    exact complete hT hCube embedding

theorem no_universal_of_generatedCNF_unsat {cube : Fixed} {required : List Pattern}
    (hUnsat : Std.Sat.CNF.Unsat (generatedCNF cube required))
    (hRequired : ∀ p ∈ required, orientedPattern p) :
    ∀ T, oriented T → respects T cube → ¬ universalAt7 T := by
  intro T hT hCube universal
  exact Std.Sat.CNF.unsat_iff_not_sat.mp hUnsat _
    (universal_satisfies_generatedCNF hT universal hCube hRequired)

def dimacsLiteral (l : Literal) : Int :=
  let id := Int.ofNat (1 + arcIndex 13 l.1.1.val l.1.2.val)
  if l.2 then id else -id

def dimacsTerm (term : Placement) : List Int :=
  (term.map dimacsLiteral).mergeSort (fun a b => decide (a.natAbs ≤ b.natAbs))

def codedPlacements (cube : Fixed) (code : Nat) : List (List Int) :=
  ((placements (patternOfCode code) cube).map dimacsTerm).eraseDups

#print axioms enumeration_iff
#print axioms placements_exact
#print axioms no_universal_of_generatedCNF_unsat

end TournamentLRAT.PlacementAudit
