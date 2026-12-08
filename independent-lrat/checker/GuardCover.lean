import FastPlacement

/-!
Coverage of concrete guard lists from a required seven-vertex pattern.
A guard extends the parent cube by its free literals. The orbit checker
accepts a relabeling or converse only after checking that it preserves
the parent and pulls the listed guard's literals into the required placement.
-/

namespace TournamentLRAT.GuardCover

open OverlapAudit PlacementAudit

def leafCube (parent : Fixed) (guard : Placement) : Fixed := fun arc =>
  match parent arc with
  | some b => some b
  | none => (guard.find? (fun l => l.1 == arc)).map Prod.snd

theorem respects_leaf {parent : Fixed} {guard : Placement} {T : Host}
    (hParent : respects T parent) (hGuard : Encoding.PlacementHolds (assignmentOf T) guard) :
    respects T (leafCube parent guard) := by
  intro arc b h
  cases hc : parent arc with
  | some fixed =>
    have eq : fixed = b := by simpa [leafCube, hc] using h
    exact (hParent arc fixed hc).trans eq
  | none =>
    cases hg : guard.find? (fun l => l.1 == arc) with
    | none => simp [leafCube, hc, hg] at h
    | some l =>
      have found : (l.1 == arc) = true :=
        List.find?_some (p := fun lit : Literal => lit.1 == arc) (a := l) hg
      have ha : l.1 = arc := beq_iff_eq.mp found
      have hb : l.2 = b := by simpa [leafCube, hc, hg] using h
      rw [← ha, ← hb]
      exact hGuard l (List.mem_of_find?_eq_some hg)

def guardFamily (parent : Fixed) (word : Nat) : List Placement :=
  (FastPlacement.neededFast parent [word]).headD []

theorem mandatory_guard {parent : Fixed} {T : Host} (hO : oriented T)
    (hParent : respects T parent) (hU : universalAt7 T) (word : Nat) :
    ∃ guard ∈ guardFamily parent word, Encoding.PlacementHolds (assignmentOf T) guard := by
  have h := FlatReceipt.needed_present (words := [word]) hO hParent hU
  apply h
  simp [guardFamily, FastPlacement.neededFast_eq, FlatReceipt.needed]

def covers (parent : Fixed) (word : Nat) (archive : List Placement) : Bool :=
  (guardFamily parent word).all archive.contains

theorem covers_sound {parent : Fixed} {word : Nat} {archive : List Placement}
    (h : covers parent word archive = true) {T : Host}
    (hO : oriented T) (hParent : respects T parent) (hU : universalAt7 T) :
    ∃ guard ∈ archive, respects T (leafCube parent guard) := by
  obtain ⟨guard, mem, holds⟩ := mandatory_guard hO hParent hU word
  have included := List.all_eq_true.mp h guard mem
  exact ⟨guard, List.contains_iff_mem.mp included, respects_leaf hParent holds⟩

def readLiteral (id : Int) : Option Literal := do
  if id == 0 then none
  else
    let arc ← FlatReceipt.hostArcs[id.natAbs - 1]?
    return (arc, decide (0 < id))

def readGuards (raw : List (List Int)) : Option (List Placement) :=
  raw.mapM (fun term => term.mapM readLiteral)

def checkSigned (cube : String) (word : Nat) (raw : List (List Int)) : Bool :=
  match parseCube cube, readGuards raw with
  | some parent, some archive => covers parent word archive
  | _, _ => false

theorem checkSigned_sound {cube : String} {word : Nat} {raw : List (List Int)}
    (h : checkSigned cube word raw = true) :
    ∃ parent archive, parseCube cube = some parent ∧ readGuards raw = some archive ∧
      ∀ T, oriented T → respects T parent → universalAt7 T →
        ∃ guard ∈ archive, respects T (leafCube parent guard) := by
  cases hc : parseCube cube with
  | none => simp [checkSigned, hc] at h
  | some parent =>
    cases hg : readGuards raw with
    | none => simp [checkSigned, hc, hg] at h
    | some archive =>
      have accepted : covers parent word archive = true := by simpa [checkSigned, hc, hg] using h
      exact ⟨parent, archive, rfl, rfl, fun _ => covers_sound accepted⟩

structure Move where
  label : HostVertex → HostVertex
  reverse : Bool

def Move.apply (m : Move) (T : Host) : Host := hostRelabel m.label m.reverse T

/-- The arc of the original host whose value determines this literal
after applying the move. -/
def Move.pull (m : Move) (l : Literal) : Literal :=
  signedArc (m.label l.1.1) (m.label l.1.2) (if m.reverse then !l.2 else l.2)

theorem Move.pull_iff {T : Host} (hO : oriented T) {m : Move}
    (hInj : Function.Injective m.label) {l : Literal} (different : l.1.1 ≠ l.1.2) :
    present T (m.pull l) ↔ present (m.apply T) l := by
  have ne : m.label l.1.1 ≠ m.label l.1.2 := fun eq => different (hInj eq)
  rw [Move.pull, signedArc_iff hO ne]
  rcases m with ⟨label, reversed⟩
  cases reversed
  · rfl
  · simp only [↓reduceIte, present, assignmentOf, Move.apply, hostRelabel]
    rw [hO _ _ ne]
    cases T (label l.1.2) (label l.1.1) <;> cases l.2 <;> decide

def allHostArcs : List Arc :=
  (List.finRange 13).flatMap fun i => (List.finRange 13).map (i, ·)

theorem mem_allHostArcs (a : Arc) : a ∈ allHostArcs := by
  exact List.mem_flatMap.mpr ⟨a.1, List.mem_finRange _, List.mem_map.mpr
    ⟨a.2, List.mem_finRange _, rfl⟩⟩

def sameCube (a b : Fixed) : Bool :=
  allHostArcs.all fun arc => a arc == b arc

theorem sameCube_sound {a b : Fixed} (h : sameCube a b = true) : a = b := by
  funext arc
  exact beq_iff_eq.mp (List.all_eq_true.mp h arc (mem_allHostArcs arc))

def checkLeafWord (parentWord : String) (raw : List Int) (leafWord : String) : Bool :=
  match parseCube parentWord, raw.mapM readLiteral, parseCube leafWord with
  | some parent, some guard, some leaf => sameCube (leafCube parent guard) leaf
  | _, _, _ => false

theorem checkLeafWord_sound {parentWord : String} {raw : List Int} {leafWord : String}
    (h : checkLeafWord parentWord raw leafWord = true) :
    ∃ parent guard, parseCube parentWord = some parent ∧ raw.mapM readLiteral = some guard ∧
      parseCube leafWord = some (leafCube parent guard) := by
  cases hp : parseCube parentWord with
  | none => simp [checkLeafWord, hp] at h
  | some parent =>
    cases hg : raw.mapM readLiteral with
    | none => simp [checkLeafWord, hp, hg] at h
    | some guard =>
      cases hl : parseCube leafWord with
      | none => simp [checkLeafWord, hp, hg, hl] at h
      | some leaf =>
        have valid : sameCube (leafCube parent guard) leaf = true := by
          simpa [checkLeafWord, hp, hg, hl] using h
        exact ⟨parent, guard, rfl, rfl, congrArg some (sameCube_sound valid).symm⟩

def Move.keeps (m : Move) (parent : Fixed) : Bool :=
  allHostArcs.all fun a =>
    match parent a with
    | none => true
    | some b =>
      let pull := m.pull (a,b)
      (a.1 != a.2) && (parent pull.1 == some pull.2)

theorem Move.keeps_sound {m : Move} {parent : Fixed} {T : Host}
    (h : m.keeps parent = true) (hInj : Function.Injective m.label) (hO : oriented T)
    (hParent : respects T parent) : respects (m.apply T) parent := by
  intro arc b hArc
  have hPair := List.all_eq_true.mp h arc (mem_allHostArcs arc)
  rw [hArc] at hPair
  have ok := Bool.and_eq_true_iff.mp hPair
  have diff : arc.1 ≠ arc.2 := by
    intro eq
    simp [eq] at ok
  have pulled : present T (m.pull (arc,b)) := hParent _ _ (beq_iff_eq.mp ok.2)
  exact (Move.pull_iff hO hInj diff).mp pulled

def Move.pullsFrom (m : Move) (known guard : Placement) : Bool :=
  guard.all fun l => (l.1.1 != l.1.2) && known.contains (m.pull l)

theorem Move.pullsFrom_sound {m : Move} {known guard : Placement} {T : Host}
    (h : m.pullsFrom known guard = true) (hInj : Function.Injective m.label) (hO : oriented T)
    (hKnown : Encoding.PlacementHolds (assignmentOf T) known) :
    Encoding.PlacementHolds (assignmentOf (m.apply T)) guard := by
  intro l mem
  have ok := Bool.and_eq_true_iff.mp (List.all_eq_true.mp h l mem)
  have diff : l.1.1 ≠ l.1.2 := by
    intro eq
    simp [eq] at ok
  have pulled := hKnown (m.pull l) (List.contains_iff_mem.mp ok.2)
  exact (Move.pull_iff hO hInj diff).mp pulled

def coversOrbit (parent : Fixed) (word : Nat) (archive : List Placement) (moves : List Move) : Bool :=
  let admissible := moves.filter fun m => injectiveCheck m.label && m.keeps parent
  (guardFamily parent word).all fun term =>
    admissible.any fun m => archive.any (m.pullsFrom term)

theorem coversOrbit_sound {parent : Fixed} {word : Nat} {archive : List Placement} {moves : List Move}
    (h : coversOrbit parent word archive moves = true) {T : Host}
    (hO : oriented T) (hParent : respects T parent) (hU : universalAt7 T) :
    ∃ guard ∈ archive, ∃ S : Host,
      Equivalent T S ∧ oriented S ∧ universalAt7 S ∧ respects S (leafCube parent guard) := by
  obtain ⟨term, inFamily, holds⟩ := mandatory_guard hO hParent hU word
  obtain ⟨move, moveOK, guarded⟩ := List.any_eq_true.mp (List.all_eq_true.mp h term inFamily)
  obtain ⟨guard, inArchive, pulled⟩ := List.any_eq_true.mp guarded
  have ok := Bool.and_eq_true_iff.mp (List.mem_filter.mp moveOK).2
  have hInj := injectiveCheck_true ok.1
  have equivalent : Equivalent T (move.apply T) := .step .refl move.label hInj move.reverse
  exact ⟨guard, inArchive, move.apply T, equivalent, oriented_relabel hO _ hInj _,
    equivalent.universal hU, respects_leaf (move.keeps_sound ok.2 hInj hO hParent)
      (move.pullsFrom_sound pulled hInj hO holds)⟩

theorem exclude_of_covers {parent : Fixed} {word : Nat} {archive : List Placement}
    (h : covers parent word archive = true)
    (excludeLeaf : ∀ guard ∈ archive, ∀ S, oriented S → respects S (leafCube parent guard) →
      ¬ universalAt7 S) :
    ∀ T, oriented T → respects T parent → ¬ universalAt7 T := by
  intro T hO hParent hU
  obtain ⟨guard, mem, hLeaf⟩ := covers_sound h hO hParent hU
  exact excludeLeaf guard mem T hO hLeaf hU

theorem exclude_of_coversOrbit {parent : Fixed} {word : Nat} {archive : List Placement}
    {moves : List Move} (h : coversOrbit parent word archive moves = true)
    (excludeLeaf : ∀ guard ∈ archive, ∀ S, oriented S → respects S (leafCube parent guard) →
      ¬ universalAt7 S) :
    ∀ T, oriented T → respects T parent → ¬ universalAt7 T := by
  intro T hO hParent hU
  obtain ⟨guard, mem, S, _, hSO, hSU, hLeaf⟩ := coversOrbit_sound h hO hParent hU
  exact excludeLeaf guard mem S hSO hLeaf hSU

def checkSignedOrbit (cube : String) (word : Nat) (raw : List (List Int)) (moves : List Move) : Bool :=
  match parseCube cube, readGuards raw with
  | some parent, some archive => coversOrbit parent word archive moves
  | _, _ => false

theorem checkSignedOrbit_sound {cube : String} {word : Nat} {raw : List (List Int)} {moves : List Move}
    (h : checkSignedOrbit cube word raw moves = true) :
    ∃ parent archive, parseCube cube = some parent ∧ readGuards raw = some archive ∧
      ∀ T, oriented T → respects T parent → universalAt7 T →
        ∃ guard ∈ archive, ∃ S : Host,
          Equivalent T S ∧ oriented S ∧ universalAt7 S ∧ respects S (leafCube parent guard) := by
  cases hc : parseCube cube with
  | none => simp [checkSignedOrbit, hc] at h
  | some parent =>
    cases hg : readGuards raw with
    | none => simp [checkSignedOrbit, hc, hg] at h
    | some archive =>
      have accepted : coversOrbit parent word archive moves = true := by
        simpa [checkSignedOrbit, hc, hg] using h
      exact ⟨parent, archive, rfl, rfl, fun _ => coversOrbit_sound accepted⟩

def outsideRotation (shift : Nat) : Move :=
  ⟨fun i => if i.val < 10 then i else ⟨10 + ((i.val - 10 + shift) % 3), by omega⟩, false⟩

#print axioms checkSigned_sound
#print axioms checkSignedOrbit_sound
#print axioms checkLeafWord_sound
#print axioms exclude_of_coversOrbit

end TournamentLRAT.GuardCover
