import Std

namespace TournamentLRAT.OverlapAudit

abbrev Vertex := Fin 7
abbrev Entry := Vertex × Vertex
abbrev Overlap := List Entry

def vertices : List Vertex := List.finRange 7

def difference (u v : Vertex) : Nat := (v.val + 7 - u.val) % 7

def paley (u v : Vertex) : Bool := [1, 2, 4].contains (difference u v)

def carousel (u v : Vertex) : Bool := [1, 2, 3].contains (difference u v)

def agrees (p q : Entry) : Bool :=
  !(p.2 == q.2) && (paley p.1 q.1 == carousel p.2 q.2)

def allowed (overlap : Overlap) (domain : List Vertex) : Prop :=
  (overlap.map Prod.fst).Sublist domain ∧ overlap.Pairwise (fun p q => agrees p q = true)

/-- Traverse the allowed Paley labels, omitting or extending at each step. -/
def enumerate : List Vertex → List Overlap
  | [] => [[]]
  | left :: rest =>
    let tails := enumerate rest
    tails ++ tails.flatMap fun tail =>
      (vertices.filter fun right => tail.all (agrees (left, right))).map
        fun right => (left, right) :: tail

theorem complete {overlap : Overlap} {domain : List Vertex} :
    allowed overlap domain → overlap ∈ enumerate domain := by
  induction domain generalizing overlap with
  | nil =>
    intro h
    cases overlap with
    | nil => simp [enumerate]
    | cons p rest => simp [allowed] at h
  | cons left rest ih =>
    intro ⟨hSub, hPair⟩
    have classify := List.sublist_cons_iff.mp hSub
    rw [enumerate, List.mem_append]
    rcases classify with hSkip | ⟨xs, hHead, hTail⟩
    · exact Or.inl (ih ⟨hSkip, hPair⟩)
    · cases overlap with
      | nil => simp at hHead
      | cons p tail =>
        have hh := List.cons.inj (List.map_cons ▸ hHead)
        have hp : p.1 = left := hh.1
        have hs : (tail.map Prod.fst).Sublist rest := hh.2 ▸ hTail
        obtain ⟨hFirst, hRest⟩ := List.pairwise_cons.mp hPair
        refine Or.inr (List.mem_flatMap.mpr ⟨tail, ih ⟨hs, hRest⟩, ?_⟩)
        apply List.mem_map.mpr
        refine ⟨p.2, List.mem_filter.mpr ⟨List.mem_finRange p.2, ?_⟩, ?_⟩
        · exact List.all_eq_true.mpr (hp ▸ hFirst)
        · have heq : (left, p.2) = p := Prod.ext hp.symm rfl
          simp [heq]

theorem sound {overlap : Overlap} {domain : List Vertex} :
    overlap ∈ enumerate domain → allowed overlap domain := by
  induction domain generalizing overlap with
  | nil =>
    simp [enumerate]
    intro h
    subst overlap
    simp [allowed]
  | cons left rest ih =>
    rw [enumerate, List.mem_append]
    rintro (hSkip | hExtend)
    · obtain ⟨hSub, hPair⟩ := ih hSkip
      exact ⟨hSub.cons left, hPair⟩
    · obtain ⟨tail, hTail, hRight⟩ := List.mem_flatMap.mp hExtend
      obtain ⟨right, hOK, rfl⟩ := List.mem_map.mp hRight
      obtain ⟨hSub, hPair⟩ := ih hTail
      have hFirst := List.all_eq_true.mp (List.mem_filter.mp hOK).2
      exact ⟨hSub.cons_cons left, List.pairwise_cons.mpr ⟨hFirst, hPair⟩⟩

theorem enumerate_iff {overlap : Overlap} {domain : List Vertex} :
    overlap ∈ enumerate domain ↔ allowed overlap domain :=
  ⟨sound, complete⟩

def parseEntry (n : Nat) : Option Entry :=
  if h₁ : n / 10 < 7 then
    if h₂ : n % 10 < 7 then some (⟨n / 10, h₁⟩, ⟨n % 10, h₂⟩)
    else none
  else none

def representativeWords : List (List Nat) :=
  [[0], [0, 11], [0, 12], [0, 13],
   [0, 11, 22], [0, 11, 23], [0, 11, 34], [0, 12, 34],
   [0, 11, 22, 34], [0, 11, 23, 34], [0, 11, 23, 65]]

def parsed : Option (List Overlap) :=
  representativeWords.mapM (fun row => row.mapM parseEntry)

def representatives : List Overlap := parsed.getD []

structure Move where
  multiplier : Nat
  leftShift : Nat
  rightShift : Nat
  reverse : Bool
  deriving Repr

def moves (rev : List Bool) : List Move :=
  rev.flatMap fun reverse =>
    [1, 2, 4].flatMap fun a =>
      (List.range 7).flatMap fun b =>
        (List.range 7).map fun d => ⟨a, b, d, reverse⟩

def affine (coefficient shift : Nat) (x : Vertex) : Vertex :=
  ⟨(coefficient * x.val + shift) % 7, Nat.mod_lt _ (by decide)⟩

def Move.onPaley (g : Move) : Vertex → Vertex :=
  affine (if g.reverse then 7 - g.multiplier else g.multiplier) g.leftShift

def Move.onCarousel (g : Move) : Vertex → Vertex :=
  affine (if g.reverse then 6 else 1) g.rightShift

def Move.act (g : Move) (m : Overlap) : Overlap :=
  (m.map fun p => (g.onPaley p.1, g.onCarousel p.2)).mergeSort
    (fun p q => decide (p.1.val ≤ q.1.val))

def Move.valid (g : Move) : Prop :=
  ∀ i j : Vertex, i ≠ j →
    g.onPaley i ≠ g.onPaley j ∧ g.onCarousel i ≠ g.onCarousel j ∧
    paley (g.onPaley i) (g.onPaley j) = (paley i j ^^ g.reverse) ∧
    carousel (g.onCarousel i) (g.onCarousel j) = (carousel i j ^^ g.reverse)

instance (g : Move) : Decidable g.valid := by
  unfold Move.valid
  infer_instance

def Move.verify (g : Move) : Bool := decide g.valid

theorem Move.verify_true {g : Move} (h : g.verify = true) : g.valid := by
  unfold Move.verify at h
  exact of_decide_eq_true h

def orbit (m : Overlap) : List Overlap := (moves [false, true]).map (fun g => g.act m)

def compatibleNonempty : List Overlap := (enumerate vertices).filter (fun m => !m.isEmpty)

def represented : List Overlap := representatives.flatMap orbit

def counts (m : List Overlap) : List Nat :=
  (List.range' 1 7).map (fun r => (m.filter (fun item => item.length == r)).length)

def distinctOrbits : List Overlap → Bool
  | [] => true
  | m :: tail => tail.all (fun t => !(orbit m).contains t) && distinctOrbits tail

def audit : Bool :=
  parsed.isSome &&
  (moves [false, true]).all Move.verify &&
  (counts compatibleNonempty == [49, 441, 1029, 588, 0, 0, 0]) &&
  (counts representatives == [1, 3, 4, 3, 0, 0, 0]) &&
  distinctOrbits representatives &&
  represented.all (fun m => compatibleNonempty.contains m) &&
  compatibleNonempty.all (fun m => represented.contains m)

/-- This finite regression checks the parsed table against the independent enumerator. -/
theorem audit_passes : audit = true := by
  decide +native

theorem all_moves_valid {g : Move} (hg : g ∈ moves [false, true]) : g.valid := by
  have h := audit_passes
  simp only [audit, Bool.and_eq_true] at h
  exact Move.verify_true (List.all_eq_true.mp h.1.1.1.1.1.2 _ hg)

/-- Every nonempty compatible list is the image of one parsed representative. -/
theorem parsed_cover {m : Overlap} (hAllowed : allowed m vertices) (hNonempty : m ≠ []) :
    ∃ r ∈ representatives, ∃ g ∈ moves [false, true], g.act r = m ∧ g.valid := by
  have hAudit := audit_passes
  simp only [audit, Bool.and_eq_true] at hAudit
  have hm : m ∈ compatibleNonempty := by
    apply List.mem_filter.mpr
    exact ⟨complete hAllowed, by cases m <;> simp_all⟩
  have hrepped : m ∈ represented :=
    List.contains_iff_mem.mp (List.all_eq_true.mp hAudit.2 _ hm)
  obtain ⟨r, hr, hmOrbit⟩ := List.mem_flatMap.mp hrepped
  obtain ⟨g, hg, hEq⟩ := List.mem_map.mp hmOrbit
  exact ⟨r, hr, g, hg, hEq, all_moves_valid hg⟩

theorem overlap_le_four {m : Overlap} (hm : allowed m vertices) : m.length ≤ 4 := by
  by_cases empty : m = []
  · simp [empty]
  obtain ⟨r, hr, g, _, rfl, _⟩ := parsed_cover hm empty
  have small : representatives.all (fun a => decide (a.length ≤ 4)) = true := by decide
  have bound := of_decide_eq_true (List.all_eq_true.mp small _ hr)
  simpa [Move.act] using bound

abbrev HostVertex := Fin 13
abbrev Arc := HostVertex × HostVertex
abbrev Host := HostVertex → HostVertex → Bool

def oriented (T : Host) : Prop := ∀ i j, i ≠ j → T i j = !T j i

def realizes (T : Host) (F : List Arc) : Prop :=
  ∀ a ∈ F, T a.1 a.2 = true

def hostRelabel (f : HostVertex → HostVertex) (reverse : Bool) (T : Host) : Host :=
  fun i j => if reverse then T (f j) (f i) else T (f i) (f j)

inductive Equivalent (T : Host) : Host → Prop
  | refl : Equivalent T T
  | step {S : Host} (h : Equivalent T S) (f : HostVertex → HostVertex)
      (hf : Function.Injective f) (reverse : Bool) :
      Equivalent T (hostRelabel f reverse S)

theorem Equivalent.trans {T S R : Host} (first : Equivalent T S) (second : Equivalent S R) :
    Equivalent T R := by
  induction second with
  | refl => exact first
  | step h f hf reverse ih => exact .step ih f hf reverse

theorem oriented_relabel {T : Host} (h : oriented T) (f : HostVertex → HostVertex)
    (hf : Function.Injective f) (reverse : Bool) : oriented (hostRelabel f reverse T) := by
  intro i j ne
  cases reverse
  · exact h _ _ (fun equal => ne (hf equal))
  · exact h _ _ (fun equal => ne (hf equal).symm)

def labelP (v : Vertex) : HostVertex := ⟨v.val, by have := v.isLt; omega⟩

def labelC (r : Overlap) (j : Vertex) : HostVertex :=
  match r.find? (fun p => p.2 == j) with
  | some pair => labelP pair.1
  | none =>
      let earlier := vertices.filter fun i => decide (i.val < j.val) && !r.any (fun p => p.2 == i)
      Fin.ofNat 13 (7 + earlier.length)

def anchorArcs (r : Overlap) : List Arc :=
  (vertices.flatMap fun i => (vertices.filter (paley i)).map fun j => (labelP i, labelP j)) ++
  (vertices.flatMap fun i => (vertices.filter (carousel i)).map fun j => (labelC r i, labelC r j))

def decimalWord (r : Overlap) : List Nat := r.map fun p => 10 * p.1.val + p.2.val

structure Pivot where
  edge : Arc
  paleyShift : Nat
  carouselShift : Nat

def pivot (r : Overlap) : Option Pivot :=
  match decimalWord r with
  | [0, 11] => some ⟨(4, 9), 1, 1⟩
  | [0, 12] => some ⟨(4, 7), 1, 2⟩
  | [0, 13] => some ⟨(4, 10), 1, 3⟩
  | [0, 11, 23, 34] => some ⟨(5, 7), 3, 4⟩
  | [0, 11, 23, 65] => some ⟨(4, 8), 1, 1⟩
  | _ => none

def Pivot.onHost (p : Pivot) (r : Overlap) (i : HostVertex) : HostVertex :=
  if bounded : i.val < 7 then labelP (affine 6 p.paleyShift ⟨i.val, bounded⟩)
  else match vertices.find? (fun j => labelC r j == i) with
    | some j => labelC r (affine 6 p.carouselShift j)
    | none => i

def injectiveCheck (f : HostVertex → HostVertex) : Bool :=
  decide (∀ i j : HostVertex, f i = f j → i = j)

theorem injectiveCheck_true {f : HostVertex → HostVertex}
    (h : injectiveCheck f = true) : Function.Injective f := by
  unfold injectiveCheck at h
  exact fun _ _ heq => (of_decide_eq_true h) _ _ heq

def Pivot.checked (p : Pivot) (r : Overlap) : Bool :=
  let f := p.onHost r
  injectiveCheck f && !(p.edge.1 == p.edge.2) &&
  (f p.edge.1 == p.edge.1) && (f p.edge.2 == p.edge.2) &&
  (anchorArcs r).all (fun a => (anchorArcs r).contains (f a.2, f a.1))

theorem pivots_pass :
    representatives.all (fun r => match pivot r with
      | none => true
      | some p => p.checked r) = true := by
  decide +native

def pivotArcs (r : Overlap) : List Arc :=
  anchorArcs r ++ ((pivot r).map (fun p => [p.edge])).getD []

theorem fix_pivot (r : Overlap) (hr : r ∈ representatives) (T : Host)
    (hO : oriented T) (hA : realizes T (anchorArcs r)) :
    ∃ S : Host, Equivalent T S ∧ oriented S ∧ realizes S (pivotArcs r) := by
  cases data : pivot r with
  | none => exact ⟨T, .refl, hO, by simpa [pivotArcs, data] using hA⟩
  | some p =>
    have checked : p.checked r = true := by
      have h := List.all_eq_true.mp pivots_pass r hr
      simpa [data] using h
    simp only [Pivot.checked, Bool.and_eq_true, beq_iff_eq] at checked
    obtain ⟨⟨⟨⟨injective, hn⟩, hl⟩, hR⟩, hArcs⟩ := checked
    have hNe : p.edge.1 ≠ p.edge.2 := by simpa using hn
    let f := p.onHost r
    have hF : Function.Injective f := injectiveCheck_true injective
    have cover (R : Host) (hRA : realizes R (anchorArcs r)) (hRE : R p.edge.1 p.edge.2 = true) :
        realizes R (pivotArcs r) := by
      intro a ha
      simp [pivotArcs, data] at ha
      rcases ha with h | rfl
      · exact hRA a h
      · exact hRE
    by_cases prev : T p.edge.1 p.edge.2 = true
    · exact ⟨T, .refl, hO, cover T hA prev⟩
    · let S := hostRelabel f true T
      refine ⟨S, .step .refl f hF true, oriented_relabel hO f hF true, cover S ?_ ?_⟩
      · intro a ha
        have m := List.contains_iff_mem.mp (List.all_eq_true.mp hArcs a ha)
        exact hA (f a.2, f a.1) m
      · change T (p.onHost r p.edge.2) (p.onHost r p.edge.1) = true
        rw [hR, hl]
        simpa [hO p.edge.2 p.edge.1 hNe.symm] using prev

def transitive3 : List Arc := [(10, 11), (10, 12), (11, 12)]

def cycle3 : List Arc := [(10, 11), (11, 12), (12, 10)]

def traceArc (i : HostVertex) (outgoing : Bool) : Arc :=
  if outgoing then (0, i) else (i, 0)

def threeOutside : List (List Arc) :=
  transitive3 :: [(false,false,false), (false,false,true), (false,true,true), (true,true,true)].map
    (fun (i,j,k) => cycle3 ++ [traceArc 10 i, traceArc 11 j, traceArc 12 k])

def faceLabels : List HostVertex := [0, 10, 11, 12]

def faceUp (b0 b1 b2 b3 b4 b5 : Bool) (i j : HostVertex) : Bool :=
  if i == 0 then if j == 10 then b0 else if j == 11 then b1 else b2
  else if i == 10 then if j == 11 then b3 else b4
  else b5

def face (b0 b1 b2 b3 b4 b5 : Bool) : Host :=
  fun i j => if i.val < j.val then faceUp b0 b1 b2 b3 b4 b5 i j
    else !(faceUp b0 b1 b2 b3 b4 b5 j i)

def faceOf (T : Host) : Host :=
  face (T 0 10) (T 0 11) (T 0 12) (T 10 11) (T 10 12) (T 11 12)

theorem face_agrees {T : Host} (h : oriented T) {i j : HostVertex}
    (hi : i ∈ faceLabels) (hj : j ∈ faceLabels) (hne : i ≠ j) : T i j = faceOf T i j := by
  simp only [faceLabels, List.mem_cons, List.not_mem_nil, or_false] at hi hj
  rcases hi with rfl | rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl | rfl
  all_goals first | exact False.elim (hne rfl) | rfl | exact h _ _ (by decide)

abbrev OutsideOrder := HostVertex × HostVertex × HostVertex

def outsideOrders : List OutsideOrder :=
  [(10,11,12), (10,12,11), (11,10,12), (11,12,10), (12,10,11), (12,11,10)]

def moveOutside (p : OutsideOrder) (i : HostVertex) : HostVertex :=
  if i == 10 then p.1 else if i == 11 then p.2.1 else if i == 12 then p.2.2 else i

def checkedOutside (p : OutsideOrder) : Bool :=
  injectiveCheck (moveOutside p) &&
  (List.finRange 13).all (fun i => !(decide (i.val < 10)) || moveOutside p i == i) &&
  faceLabels.all (fun i => faceLabels.contains (moveOutside p i))

theorem outsideMoves_pass : outsideOrders.all checkedOutside = true := by decide

theorem outsideArcs_pass :
    threeOutside.all (fun D => D.all (fun a =>
      faceLabels.contains a.1 && faceLabels.contains a.2 && !(a.1 == a.2))) = true := by decide

def canNormalizeFace (T : Host) : Bool :=
  outsideOrders.any (fun p => threeOutside.any (fun D =>
    D.all (fun a => T (moveOutside p a.1) (moveOutside p a.2))))

theorem every_face_pass :
    ∀ b0 b1 b2 b3 b4 b5 : Bool, canNormalizeFace (face b0 b1 b2 b3 b4 b5) = true := by decide

theorem cover_three_outside (T : Host) (hO : oriented T) :
    ∃ f : HostVertex → HostVertex, Function.Injective f ∧ (∀ i, i.val < 10 → f i = i) ∧
      ∃ D ∈ threeOutside, realizes (hostRelabel f false T) D := by
  have hex : canNormalizeFace (faceOf T) = true := every_face_pass _ _ _ _ _ _
  obtain ⟨p, hp, hd⟩ := List.any_eq_true.mp hex
  obtain ⟨D, hD, hAll⟩ := List.any_eq_true.mp hd
  have ch := List.all_eq_true.mp outsideMoves_pass p hp
  simp only [checkedOutside, Bool.and_eq_true] at ch
  obtain ⟨⟨inj, inside⟩, mapsLocal⟩ := ch
  refine ⟨moveOutside p, injectiveCheck_true inj, ?_, D, hD, ?_⟩
  · intro i hi
    have bit := List.all_eq_true.mp inside i (List.mem_finRange i)
    simpa [hi] using bit
  · intro a ha
    have validD := List.all_eq_true.mp outsideArcs_pass D hD
    have validA := List.all_eq_true.mp validD a ha
    simp only [Bool.and_eq_true, List.contains_iff_mem] at validA
    obtain ⟨⟨h1, h2⟩, hn⟩ := validA
    have g1 := List.contains_iff_mem.mp (List.all_eq_true.mp mapsLocal _ h1)
    have g2 := List.contains_iff_mem.mp (List.all_eq_true.mp mapsLocal _ h2)
    have gd : moveOutside p a.1 ≠ moveOutside p a.2 :=
      fun e => by have contradiction := injectiveCheck_true inj e; simp [contradiction] at hn
    exact (face_agrees hO g1 g2 gd).trans (List.all_eq_true.mp hAll a ha)

def swapOutsideTwo (i : HostVertex) : HostVertex :=
  if i == 11 then 12 else if i == 12 then 11 else i

theorem swapOutsideTwo_facts :
    injectiveCheck swapOutsideTwo = true ∧
    (∀ i : HostVertex, i.val < 11 → swapOutsideTwo i = i) := by decide

theorem cover_two_outside (T : Host) (hO : oriented T) :
    ∃ f : HostVertex → HostVertex, Function.Injective f ∧ (∀ i, i.val < 11 → f i = i) ∧
      realizes (hostRelabel f false T) [(11,12)] := by
  by_cases h : T 11 12 = true
  · refine ⟨id, (fun _ _ e => e), (fun _ _ => rfl), ?_⟩
    intro a ha
    obtain rfl : a = (11,12) := by simpa using ha
    exact h
  · refine ⟨swapOutsideTwo, injectiveCheck_true swapOutsideTwo_facts.1,
      swapOutsideTwo_facts.2, ?_⟩
    intro a ha
    obtain rfl : a = (11,12) := by simpa using ha
    change T (swapOutsideTwo 11) (swapOutsideTwo 12) = true
    change T 12 11 = true
    simpa [hO (12 : HostVertex) 11 (by decide)] using h

def outsideOptions (r : Overlap) : List (List Arc) :=
  if r.length = 4 then threeOutside
  else if r.length = 3 then [[(11,12)]]
  else [[]]

def normalized (r : Overlap) : List (List Arc) :=
  (outsideOptions r).map (fun D => pivotArcs r ++ D)

def allNormalized : List (List Arc) := representatives.flatMap normalized

theorem normalized_count : allNormalized.length = 23 := by decide

theorem pivotArcs_inside :
    representatives.all (fun r => (pivotArcs r).all (fun a =>
      decide (a.1.val < 14 - r.length ∧ a.2.val < 14 - r.length))) = true := by
  decide +native

theorem keeps_anchors (r : Overlap) (hr : r ∈ representatives) (T : Host)
    (hT : realizes T (pivotArcs r)) (f : HostVertex → HostVertex)
    (hf : ∀ i, i.val < 14 - r.length → f i = i) :
    realizes (hostRelabel f false T) (pivotArcs r) := by
  intro a ha
  have bits := List.all_eq_true.mp pivotArcs_inside r hr
  have inside := of_decide_eq_true (List.all_eq_true.mp bits a ha)
  change T (f a.1) (f a.2) = true
  rw [hf _ inside.1, hf _ inside.2]
  exact hT a ha

theorem normalize_from_anchor (r : Overlap) (hr : r ∈ representatives)
    (T : Host) (hO : oriented T) (hA : realizes T (anchorArcs r)) :
    ∃ D ∈ normalized r, ∃ S : Host, Equivalent T S ∧ realizes S D := by
  obtain ⟨U, hTU, hUO, hUA⟩ := fix_pivot r hr T hO hA
  suffices claim : ∃ D ∈ outsideOptions r, ∃ S : Host,
      Equivalent T S ∧ realizes S (pivotArcs r) ∧ realizes S D by
    obtain ⟨D, hD, S, hTS, hSP, hSD⟩ := claim
    refine ⟨pivotArcs r ++ D, List.mem_map.mpr ⟨D, hD, rfl⟩, S, hTS, ?_⟩
    intro a ha
    rcases List.mem_append.mp ha with h | h
    · exact hSP _ h
    · exact hSD _ h
  by_cases four : r.length = 4
  · obtain ⟨f, hF, inside, D, hD, hU⟩ := cover_three_outside U hUO
    refine ⟨D, by simpa [outsideOptions, four] using hD, hostRelabel f false U,
      .step hTU f hF false, keeps_anchors r hr U hUA f ?_, hU⟩
    intro i hi
    exact inside i (by simpa [four] using hi)
  by_cases three : r.length = 3
  · obtain ⟨f, hF, inside, hU⟩ := cover_two_outside U hUO
    refine ⟨[(11,12)], by simp [outsideOptions, three], hostRelabel f false U,
      .step hTU f hF false, keeps_anchors r hr U hUA f ?_, hU⟩
    intro i hi
    exact inside i (by simpa [three] using hi)
  · exact ⟨[], by simp [outsideOptions, four, three], U, hTU, hUA, by simp [realizes]⟩

theorem normalize_to_concrete_cases (r : Overlap) (hr : r ∈ representatives)
    (T : Host) (hO : oriented T) (hA : realizes T (anchorArcs r)) :
    ∃ D ∈ allNormalized, ∃ S : Host, Equivalent T S ∧ realizes S D := by
  obtain ⟨D, h, S, eqv, hD⟩ := normalize_from_anchor r hr T hO hA
  exact ⟨D, List.mem_flatMap.mpr ⟨r, hr, h⟩, S, eqv, hD⟩

def encodeCube (arcs : List Arc) : String := String.ofList <|
  (List.finRange 13).flatMap fun i =>
    ((List.finRange 13).filter fun j => decide (i.val < j.val)).map fun j =>
      if arcs.contains (i,j) then '1'
      else if arcs.contains (j,i) then '0' else '?'

/-- Ordered input cube strings from the independent SAT generator sat_cases.py. -/
def satCubeWords : List String :=
  ["11010011100011010??????1101??????110??????11??????1????????????111001110111111",
   "11010011000?1101011100?1101??????110??????11??1???1????????????1110?111?11?1??",
   "11010011000?1101001110?1101??????110??????111?????1????????????1100?111?11?1??",
   "11010011000?1101000111?1101??????110??????11???1??1????????????1100?110?11?1??",
   "1101001000??110101100??11011110??110??????11??????1????????????111??11??1????1",
   "1101001000??110101100??11010111??110??????11??????1????????????110??11??1????1",
   "1101001100??110101100??1101??????1100011??11??????1????????????110??11??1????1",
   "1101001100??110100110??1101??????1100011??11??????1????????????100??11??1????1",
   "110100100???11010100???1101110???110011???11??????1????????????11???1??????111",
   "11010010000011010100???1101110???110011???11??????1????????????11???1??????101",
   "11010010000111010100???1101110???110011???11??????1????????????11???1??????101",
   "11010010001111010100???1101110???110011???11??????1????????????11???1??????101",
   "11010010011111010100???1101110???110011???11??????1????????????11???1??????101",
   "110100100???11010100???1101011???110011???11??????11???????????10???1??????111",
   "11010010000011010100???1101011???110011???11??????11???????????10???1??????101",
   "11010010000111010100???1101011???110011???11??????11???????????10???1??????101",
   "11010010001111010100???1101011???110011???11??????11???????????10???1??????101",
   "11010010011111010100???1101011???110011???11??????11???????????10???1??????101",
   "110100100???11010110???1101011???110??????11?1????1??????001???10???1??????111",
   "11010010000011010110???1101011???110??????11?1????1??????001???10???1??????101",
   "11010010000111010110???1101011???110??????11?1????1??????001???10???1??????101",
   "11010010001111010110???1101011???110??????11?1????1??????001???10???1??????101",
   "11010010011111010110???1101011???110??????11?1????1??????001???10???1??????101"]

/-- Byte-for-byte agreement of Lean's concrete normalized arcs and the SAT case words. -/
theorem normalized_eq_sat_cubes : allNormalized.map encodeCube = satCubeWords := by
  decide +native

theorem normalize_to_sat_cubes (r : Overlap) (hr : r ∈ representatives)
    (T : Host) (hO : oriented T) (hA : realizes T (anchorArcs r)) :
    ∃ D, encodeCube D ∈ satCubeWords ∧ ∃ S : Host, Equivalent T S ∧ realizes S D := by
  obtain ⟨D, h, S, eqv, hD⟩ := normalize_to_concrete_cases r hr T hO hA
  exact ⟨D, normalized_eq_sat_cubes ▸ List.mem_map.mpr ⟨D, h, rfl⟩, S, eqv, hD⟩

def AnchorEmbedding (pattern : Vertex → Vertex → Bool) (T : Host)
    (labels : Vertex → HostVertex) : Prop :=
  Function.Injective labels ∧ ∀ i j, i ≠ j → T (labels i) (labels j) = pattern i j

def findMatch (p c : Vertex → HostVertex) (i : Vertex) : Option Vertex :=
  vertices.find? (fun j => p i == c j)

def intersection (p c : Vertex → HostVertex) (domain : List Vertex) : Overlap :=
  domain.filterMap fun i => (findMatch p c i).map (fun j => (i,j))

theorem findMatch_eq {p c : Vertex → HostVertex} (hc : Function.Injective c) {i j : Vertex} :
    findMatch p c i = some j ↔ p i = c j := by
  constructor
  · intro h
    have hb : (p i == c j) = true := List.find?_some (p := fun k => p i == c k) h
    exact beq_iff_eq.mp hb
  · intro h
    cases hFind : findMatch p c i with
    | none =>
      have hne := List.find?_eq_none.mp hFind j (List.mem_finRange j)
      exact False.elim (hne (beq_iff_eq.mpr h))
    | some k =>
      have hb : (p i == c k) = true := List.find?_some (p := fun w => p i == c w) hFind
      have hk : p i = c k := beq_iff_eq.mp hb
      have e := hc (hk.symm.trans h)
      exact congrArg some e

theorem intersection_spec {p c : Vertex → HostVertex} (hc : Function.Injective c)
    {domain : List Vertex} {i j : Vertex} :
    (i,j) ∈ intersection p c domain ↔ i ∈ domain ∧ p i = c j := by
  unfold intersection
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨u, hu, hm⟩
    cases hf : findMatch p c u with
    | none => simp [hf] at hm
    | some v =>
      have he : (u,v) = (i,j) := by simpa [hf] using hm
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      exact ⟨hu, (findMatch_eq hc).mp hf⟩
  · rintro ⟨hi, eq⟩
    exact ⟨i, hi, by simp [(findMatch_eq hc).mpr eq]⟩

theorem intersection_allowed {T : Host} {p c : Vertex → HostVertex}
    (hp : AnchorEmbedding paley T p) (hc : AnchorEmbedding carousel T c)
    {domain : List Vertex} (noDup : domain.Nodup) : allowed (intersection p c domain) domain := by
  induction domain with
  | nil => simp [intersection, allowed]
  | cons i tail ih =>
    have ⟨hn, ht⟩ := List.nodup_cons.mp noDup
    have prior := ih ht
    cases hf : findMatch p c i with
    | none =>
      have hskip : intersection p c (i :: tail) = intersection p c tail := by simp [intersection, hf]
      rw [hskip]
      exact ⟨prior.1.cons i, prior.2⟩
    | some j =>
      have hadd : intersection p c (i :: tail) = (i, j) :: intersection p c tail := by
        simp [intersection, hf]
      rw [hadd]
      have primary : p i = c j := (findMatch_eq hc.1).mp hf
      refine ⟨prior.1.cons_cons i, List.pairwise_cons.mpr ⟨?_, prior.2⟩⟩
      rintro ⟨u,v⟩ hu
      obtain ⟨inTail, other⟩ := (intersection_spec hc.1).mp hu
      have sourceDistinct : i ≠ u := fun eq => hn (eq.symm ▸ inTail)
      have targetDistinct : j ≠ v := fun eq =>
        sourceDistinct (hp.1 (primary.trans ((congrArg c eq).trans other.symm)))
      have hEq : T (p i) (p u) = T (c j) (c v) := by rw [primary, other]
      have hArc := (hp.2 i u sourceDistinct).symm.trans (hEq.trans (hc.2 j v targetDistinct))
      simp [agrees, targetDistinct, hArc]

theorem intersection_nonempty {p c : Vertex → HostVertex} (hp : Function.Injective p)
    (hc : Function.Injective c) : intersection p c vertices ≠ [] := by
  intro empty
  have uniq (f : Vertex → HostVertex) (hf : Function.Injective f) : (vertices.map f).Nodup := by
    change (vertices.map f).Pairwise (fun v w => v ≠ w)
    rw [List.pairwise_map]
    exact List.Pairwise.imp (fun h hfEq => h (hf hfEq)) (List.nodup_finRange 7)
  have no : ((vertices.map p) ++ (vertices.map c)).Nodup := by
    apply List.nodup_append.mpr
    refine ⟨uniq p hp, uniq c hc, ?_⟩
    intro x hx y hy xy
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hy
    have full := (intersection_spec hc).mpr ⟨hi, xy⟩
    rw [empty] at full
    simp at full
  have bound := no.length_le_of_subset (l₂ := List.finRange 13)
    (by intro x _; exact List.mem_finRange x)
  simp [vertices] at bound

def transpose (a b : HostVertex) (x : HostVertex) : HostVertex :=
  if x = a then b else if x = b then a else x

theorem transpose_left (a b : HostVertex) : transpose a b a = b := by simp [transpose]

theorem transpose_involutive (a b : HostVertex) :
    ∀ x, transpose a b (transpose a b x) = x := by
  intro x
  by_cases eq : a = b
  · subst b
    by_cases e : x = a <;> simp [transpose, e]
  by_cases ea : x = a
  · subst x
    simp [transpose, Ne.symm eq]
  by_cases eb : x = b
  · subst x
    simp [transpose, Ne.symm eq]
  · simp [transpose, ea, eb]

theorem transpose_injective (a b : HostVertex) : Function.Injective (transpose a b) := by
  intro x y h
  simpa [transpose_involutive] using congrArg (transpose a b) h

theorem extend_pairs {pairs : List Arc}
    (compatible : pairs.Pairwise (fun a b => a.1 ≠ b.1 ∧ a.2 ≠ b.2)) :
    ∃ f : HostVertex → HostVertex, Function.Injective f ∧ ∀ a ∈ pairs, f a.1 = a.2 := by
  induction pairs with
  | nil => exact ⟨id, (fun _ _ h => h), by simp⟩
  | cons first tail ih =>
    obtain ⟨new, safe⟩ := List.pairwise_cons.mp compatible
    obtain ⟨f, inj, prior⟩ := ih safe
    refine ⟨transpose (f first.1) first.2 ∘ f, (transpose_injective _ _).comp inj, ?_⟩
    intro a ha
    rcases List.mem_cons.mp ha with rfl | old
    · exact transpose_left _ _
    · obtain ⟨differentSource, differentTarget⟩ := new a old
      have diff : f a.1 ≠ f first.1 := fun h => differentSource (inj h).symm
      have diff' : f a.1 ≠ first.2 := by simpa [prior a old] using differentTarget.symm
      change transpose (f first.1) first.2 (f a.1) = a.2
      simpa [transpose, diff, diff'] using prior a old

theorem extend_two {xP xC p c : Vertex → HostVertex}
    (hxP : Function.Injective xP) (hxC : Function.Injective xC)
    (hp : Function.Injective p) (hc : Function.Injective c)
    (align : ∀ i j, xP i = xC j ↔ p i = c j) :
    ∃ f : HostVertex → HostVertex, Function.Injective f ∧
       (∀ i, f (xP i) = p i) ∧ (∀ j, f (xC j) = c j) := by
  let onlyC := vertices.filter (fun j => !(decide (∃ i : Vertex, xP i = xC j)))
  let first := vertices.map (fun i => (xP i, p i))
  let second := onlyC.map (fun j => (xC j, c j))
  have eligible : ∀ j, j ∈ onlyC ↔ ¬ ∃ i : Vertex, xP i = xC j := by
    intro j
    unfold onlyC vertices
    simp [List.mem_finRange]
  have hFirst : first.Pairwise (fun a b => a.1 ≠ b.1 ∧ a.2 ≠ b.2) := by
    dsimp [first]
    rw [List.pairwise_map]
    exact List.Pairwise.imp (fun h => ⟨fun e => h (hxP e), fun e => h (hp e)⟩)
      (List.nodup_finRange 7)
  have hSecond : second.Pairwise (fun a b => a.1 ≠ b.1 ∧ a.2 ≠ b.2) := by
    dsimp [second]
    rw [List.pairwise_map]
    have original : onlyC.Nodup := List.Pairwise.sublist List.filter_sublist
      (List.nodup_finRange 7)
    exact List.Pairwise.imp (fun h => ⟨fun e => h (hxC e), fun e => h (hc e)⟩) original
  have safe : (first ++ second).Pairwise (fun a b => a.1 ≠ b.1 ∧ a.2 ≠ b.2) := by
    apply List.pairwise_append.mpr
    refine ⟨hFirst, hSecond, ?_⟩
    intro a ha b hb
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp ha
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hb
    have diff : xP i ≠ xC j := fun eq => (eligible j).mp hj ⟨i,eq⟩
    exact ⟨diff, fun eq => diff ((align i j).mpr eq)⟩
  obtain ⟨f, hF, covers⟩ := extend_pairs safe
  have coversP : ∀ i, f (xP i) = p i :=
    fun i => covers (xP i,p i) (List.mem_append.mpr
      (Or.inl (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)))
  refine ⟨f, hF, coversP, ?_⟩
  intro j
  by_cases matchP : ∃ i : Vertex, xP i = xC j
  · obtain ⟨i, hij⟩ := matchP
    rw [← hij, coversP, (align i j).mp hij]
  · exact covers (xC j, c j) (List.mem_append.mpr
      (Or.inr (List.mem_map.mpr ⟨j, (eligible j).mpr matchP, rfl⟩)))

def labelsFaithful (r : Overlap) : Prop :=
   Function.Injective (labelC r) ∧ ∀ i j, labelP i = labelC r j ↔ (i,j) ∈ r

instance (r : Overlap) : Decidable (labelsFaithful r) := by
  unfold labelsFaithful Function.Injective
  infer_instance

theorem labelFaithfulness_passes :
    representatives.all (fun r => decide (labelsFaithful r)) = true := by decide +native

theorem labelP_injective : Function.Injective labelP := by
  intro i j h
  apply Fin.ext
  exact congrArg (fun v : HostVertex => v.val) h

theorem Move.paley_injective (g : Move) (h : g.valid) :
    Function.Injective g.onPaley := by
  intro i j e
  by_cases eq : i = j
  · exact eq
  · exact False.elim ((h i j eq).1 e)

theorem Move.carousel_injective (g : Move) (h : g.valid) :
    Function.Injective g.onCarousel := by
  intro i j e
  by_cases eq : i = j
  · exact eq
  · exact False.elim ((h i j eq).2.1 e)

theorem overlap_aligns {p c : Vertex → HostVertex} (hc : Function.Injective c)
    (g : Move) (hG : g.valid) (r : Overlap) (matchR : g.act r = intersection p c vertices)
    (i j : Vertex) : (i,j) ∈ r ↔ p (g.onPaley i) = c (g.onCarousel j) := by
  constructor
  · intro present
    have im : (g.onPaley i, g.onCarousel j) ∈ g.act r := by
      unfold Move.act
      apply List.mem_mergeSort.mpr
      exact List.mem_map.mpr ⟨(i,j), present, rfl⟩
    rw [matchR] at im
    exact ((intersection_spec hc).mp im).2
  · intro coincides
    have im : (g.onPaley i, g.onCarousel j) ∈ intersection p c vertices :=
      (intersection_spec hc).mpr ⟨List.mem_finRange _, coincides⟩
    rw [← matchR, Move.act, List.mem_mergeSort] at im
    obtain ⟨⟨i', j'⟩, h, eq⟩ := List.mem_map.mp im
    obtain ⟨iEq, jEq⟩ := Prod.mk.inj eq
    obtain rfl := g.paley_injective hG iEq
    obtain rfl := g.carousel_injective hG jEq
    exact h

theorem orient_anchor {P : Vertex → Vertex → Bool} {T : Host} {p : Vertex → HostVertex}
    (hO : oriented T) (hP : AnchorEmbedding P T p)
    {m : Vertex → Vertex} (hM : Function.Injective m) {rev : Bool}
    (preserves : ∀ i j, i ≠ j → P (m i) (m j) = (P i j ^^ rev))
    {f : HostVertex → HostVertex} {label : Vertex → HostVertex}
    (transfer : ∀ i, f (label i) = p (m i)) {i j : Vertex} (iNe : i ≠ j) :
    hostRelabel f rev T (label i) (label j) = P i j := by
  have mNe : m i ≠ m j := fun e => iNe (hM e)
  have after := (hP.2 _ _ mNe).trans (preserves i j iNe)
  cases rev
  · simpa [hostRelabel, transfer] using after
  · have pre := hO (p (m j)) (p (m i)) (fun e => mNe (hP.1 e).symm)
    simp [hostRelabel, transfer, pre, after]

theorem equivalent_to_anchor_template (T : Host) (hO : oriented T)
    {p c : Vertex → HostVertex} (hp : AnchorEmbedding paley T p)
    (hc : AnchorEmbedding carousel T c) :
    ∃ r ∈ representatives, ∃ S : Host,
      Equivalent T S ∧ oriented S ∧ realizes S (anchorArcs r) := by
  have well := intersection_allowed hp hc (List.nodup_finRange 7)
  have nonempty := intersection_nonempty hp.1 hc.1
  obtain ⟨r, hr, g, _, heq, hg⟩ := parsed_cover well nonempty
  have hLabels := of_decide_eq_true (List.all_eq_true.mp labelFaithfulness_passes r hr)
  have injP := g.paley_injective hg
  have injC := g.carousel_injective hg
  obtain ⟨f, hF, extendsP, extendsC⟩ := extend_two labelP_injective hLabels.1
    (hp.1.comp injP) (hc.1.comp injC)
    (fun i j => (hLabels.2 i j).trans (overlap_aligns hc.1 g hg r heq i j))
  let S := hostRelabel f g.reverse T
  refine ⟨r, hr, S, .step .refl f hF _, oriented_relabel hO f hF _, ?_⟩
  intro a h
  unfold anchorArcs at h
  rcases List.mem_append.mp h with hpArc | hcArc
  · obtain ⟨i, _, hRow⟩ := List.mem_flatMap.mp hpArc
    obtain ⟨j, hCol, rfl⟩ := List.mem_map.mp hRow
    have hArc := (List.mem_filter.mp hCol).2
    have ne : i ≠ j := by
      intro e
      subst j
      have hz : difference i i = 0 := by unfold difference; have := i.isLt; omega
      simp [paley, hz] at hArc
    exact (orient_anchor hO hp injP (fun i j e => (hg i j e).2.2.1)
      (fun i => extendsP i) ne).trans hArc
  · obtain ⟨i, _, hRow⟩ := List.mem_flatMap.mp hcArc
    obtain ⟨j, hCol, rfl⟩ := List.mem_map.mp hRow
    have hArc := (List.mem_filter.mp hCol).2
    have ne : i ≠ j := by
      intro e
      subst j
      have hz : difference i i = 0 := by unfold difference; have := i.isLt; omega
      simp [carousel, hz] at hArc
    exact (orient_anchor hO hc injC (fun i j e => (hg i j e).2.2.2)
      (fun i => extendsC i) ne).trans hArc

theorem all_anchor_hosts_covered (T : Host) (hO : oriented T)
    {p c : Vertex → HostVertex} (hp : AnchorEmbedding paley T p)
    (hc : AnchorEmbedding carousel T c) :
    ∃ D, encodeCube D ∈ satCubeWords ∧ ∃ S : Host, Equivalent T S ∧ realizes S D := by
  obtain ⟨r, hr, U, hTU, hUO, hUA⟩ := equivalent_to_anchor_template T hO hp hc
  obtain ⟨D, hD, S, hUS, hSD⟩ := normalize_to_sat_cubes r hr U hUO hUA
  exact ⟨D, hD, S, hTU.trans hUS, hSD⟩

def orientedPattern (P : Vertex → Vertex → Bool) : Prop :=
  ∀ i j, i ≠ j → P i j = !P j i

def universalAt7 (T : Host) : Prop :=
  ∀ P : Vertex → Vertex → Bool, orientedPattern P →
    ∃ labels : Vertex → HostVertex, AnchorEmbedding P T labels

theorem hostSurjective {f : HostVertex → HostVertex} (hf : Function.Injective f) :
    Function.Surjective f := by
  intro j
  by_cases existsV : ∃ i, f i = j
  · exact existsV
  · have distinct : ((List.finRange 13).map f).Nodup := by
      change ((List.finRange 13).map f).Pairwise (fun a b => a ≠ b)
      rw [List.pairwise_map]
      exact List.Pairwise.imp (fun h eq => h (hf eq)) (List.nodup_finRange 13)
    have hSub : ∀ i ∈ (List.finRange 13).map f, i ∈ (List.finRange 13).erase j := by
      intro i hi
      obtain ⟨k, _, rfl⟩ := List.mem_map.mp hi
      exact (List.mem_erase_of_ne (fun eq => existsV ⟨k,eq⟩)).mpr (List.mem_finRange _)
    have bound := distinct.length_le_of_subset hSub
    have rightSize : ((List.finRange 13).erase j).length = 12 := by
      simp [List.length_erase_of_mem (List.mem_finRange j)]
    simp [rightSize] at bound

def patternRelabel (rev : Bool) (P : Vertex → Vertex → Bool) : Vertex → Vertex → Bool :=
  fun i j => if rev then P j i else P i j

theorem preserves_universalAt7 (T : Host) (hU : universalAt7 T)
    (f : HostVertex → HostVertex) (hf : Function.Injective f) (rev : Bool) :
    universalAt7 (hostRelabel f rev T) := by
  classical
  intro P hP
  have hFlip : orientedPattern (patternRelabel rev P) := by
    cases rev
    · exact hP
    · intro i j h
      exact hP j i h.symm
  obtain ⟨lab, hl⟩ := hU (patternRelabel rev P) hFlip
  let inv (i : HostVertex) : HostVertex := Classical.choose (hostSurjective hf i)
  have covers (i) : f (inv i) = i := Classical.choose_spec (hostSurjective hf i)
  refine ⟨inv ∘ lab, ?_, ?_⟩
  · intro i j e
    apply hl.1
    simpa [Function.comp_apply, covers] using congrArg f e
  · intro i j ne
    cases rev
    · simpa [hostRelabel, patternRelabel, covers] using hl.2 i j ne
    · simpa [hostRelabel, patternRelabel, covers] using hl.2 j i ne.symm

theorem Equivalent.universal {T S : Host} (h : Equivalent T S) (hU : universalAt7 T) :
    universalAt7 S := by
  induction h with
  | refl => exact hU
  | step _ f hf rev ih => exact preserves_universalAt7 _ ih f hf rev

theorem universal_hosts_covered (T : Host) (hO : oriented T) (hU : universalAt7 T) :
    ∃ D, encodeCube D ∈ satCubeWords ∧
      ∃ S : Host, Equivalent T S ∧ universalAt7 S ∧ realizes S D := by
  have hPaley : ∀ i j, i ≠ j → paley i j = !paley j i := by decide
  have hCarousel : ∀ i j, i ≠ j → carousel i j = !carousel j i := by decide
  obtain ⟨p, hp⟩ := hU paley hPaley
  obtain ⟨c, hc⟩ := hU carousel hCarousel
  obtain ⟨D, hD, S, equiv, hRealizes⟩ := all_anchor_hosts_covered T hO hp hc
  exact ⟨D, hD, S, equiv, equiv.universal hU, hRealizes⟩

#print axioms enumerate_iff
#print axioms parsed_cover
#print axioms normalize_from_anchor
#print axioms normalize_to_sat_cubes
#print axioms all_anchor_hosts_covered
#print axioms universal_hosts_covered

end TournamentLRAT.OverlapAudit
