import TournamentUniversal.Core

namespace TournamentUniversal.Lower

/-- One Boolean value for every currently free arc. -/
abbrev Assignment (ι : Type) := ι → Bool

/-- A partial assignment. The absent value leaves the arc unconstrained. -/
abbrev Cube (ι : Type) := ι → Option Bool

def Matches (cube : Cube ι) (assignment : Assignment ι) : Prop :=
  ∀ i b, cube i = some b → assignment i = b

def Compatible (left right : Cube ι) : Prop :=
  ∀ i a b, left i = some a → right i = some b → a = b

def join (left right : Cube ι) : Cube ι := fun i =>
  match left i with
  | none => right i
  | some b => some b

/-- The overlap consistency test cannot discard an assignment satisfying both cubes. -/
theorem compatible_of_matches {left right : Cube ι} {assignment : Assignment ι}
    (hl : Matches left assignment) (hr : Matches right assignment) :
    Compatible left right := by
  intro i a b ha hb
  exact (hl i a ha).symm.trans (hr i b hb)

/-- A compatible join imposes exactly the constraints of its two inputs. -/
theorem matches_join_iff {left right : Cube ι} {assignment : Assignment ι}
    (h : Compatible left right) :
    Matches (join left right) assignment ↔
      Matches left assignment ∧ Matches right assignment := by
  constructor
  · intro hj
    constructor
    · intro i b hb
      exact hj i b (by simp [join, hb])
    · intro i b hb
      cases hl : left i with
      | none => exact hj i b (by simp [join, hl, hb])
      | some a =>
        have hab := h i a b hl hb
        exact (hj i a (by simp [join, hl])).trans hab
  · rintro ⟨hl, hr⟩ i b hb
    cases hleft : left i with
    | none => exact hr i b (by simpa [join, hleft] using hb)
    | some a => exact hl i b (by simpa [join, hleft] using hb)

def wordAssignment (word : BitVec n) : Assignment (Fin n) := fun i =>
  word.getLsbD i.val

def wordCube (mask bits : BitVec n) : Cube (Fin n) := fun i =>
  if mask.getLsbD i.val then some (bits.getLsbD i.val) else none

theorem word_cube_some_iff (mask bits : BitVec n) (i : Fin n) (b : Bool) :
    wordCube mask bits i = some b ↔ mask.getLsbD i.val = true ∧ bits.getLsbD i.val = b := by
  cases h : mask.getLsbD i.val <;> simp [wordCube, h, -BitVec.getLsbD_eq_getElem]

private theorem bool_xor_false_iff (a b : Bool) : (a ^^ b) = false ↔ a = b := by
  cases a <;> cases b <;> decide

/-- The C++ masked-XOR match test implements the cube predicate at any width. -/
theorem word_matches_iff (mask bits assignment : BitVec n) :
    (((assignment ^^^ bits) &&& mask) = 0) ↔
      Matches (wordCube mask bits) (wordAssignment assignment) := by
  constructor
  · intro h i b hi
    obtain ⟨hm, hb⟩ := (word_cube_some_iff mask bits i b).1 hi
    have hbit := congrArg (fun v : BitVec n => v.getLsbD i.val) h
    change (((assignment ^^^ bits) &&& mask).getLsbD i.val) = (0#n).getLsbD i.val at hbit
    rw [BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_zero, hm, hb, Bool.and_true] at hbit
    exact (bool_xor_false_iff _ _).1 hbit
  · intro h
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    change (((assignment ^^^ bits) &&& mask).getLsbD i) = (0#n).getLsbD i
    rw [BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_zero]
    cases hm : mask.getLsbD i with
    | false => exact Bool.and_false _
    | true =>
      have he := h ⟨i, hi⟩ (bits.getLsbD i)
        ((word_cube_some_iff mask bits ⟨i, hi⟩ _).2 ⟨hm, rfl⟩)
      rw [Bool.and_true]
      exact (bool_xor_false_iff _ _).2 he

/-- The C++ intersection only rejects overlapping bits with unequal orientations. -/
theorem word_compatible_iff (lm lb rm rb : BitVec n) :
    (((lb ^^^ rb) &&& (lm &&& rm)) = 0) ↔ Compatible (wordCube lm lb) (wordCube rm rb) := by
  rw [word_matches_iff]
  constructor
  · intro h i a b ha hb
    obtain ⟨hml, hbl⟩ := (word_cube_some_iff lm lb i a).1 ha
    obtain ⟨hmr, hbr⟩ := (word_cube_some_iff rm rb i b).1 hb
    have hc : wordCube (lm &&& rm) rb i = some b :=
      (word_cube_some_iff _ _ _ _).2 ⟨by simp only [BitVec.getLsbD_and, hml, hmr, Bool.and_true], hbr⟩
    exact hbl.symm.trans (h i b hc)
  · intro h i b hi
    obtain ⟨hm, hbr⟩ := (word_cube_some_iff (lm &&& rm) rb i b).1 hi
    have hm' : lm.getLsbD i.val = true ∧ rm.getLsbD i.val = true := by
      simpa [BitVec.getLsbD_and] using hm
    exact h i _ b ((word_cube_some_iff lm lb i _).2 ⟨hm'.1, rfl⟩)
      ((word_cube_some_iff rm rb i b).2 ⟨hm'.2, hbr⟩)

def MaskNormalized (mask bits : BitVec n) : Prop :=
  ∀ i : Fin n, mask.getLsbD i.val = false → bits.getLsbD i.val = false

private theorem word_join_bit :
    ∀ lm lb rm rb : Bool, (lm = false → lb = false) → (rm = false → rb = false) →
      (lm = true → rm = true → lb = rb) →
      (if lm || rm then some (lb || rb) else none) =
        (match (if lm then some lb else none) with
        | none => if rm then some rb else none
        | some b => some b) := by
  decide

theorem word_join_eq (lm lb rm rb : BitVec n)
    (hl : MaskNormalized lm lb) (hr : MaskNormalized rm rb)
    (hc : Compatible (wordCube lm lb) (wordCube rm rb)) :
    wordCube (lm ||| rm) (lb ||| rb) = join (wordCube lm lb) (wordCube rm rb) := by
  funext i
  have same : lm.getLsbD i.val = true → rm.getLsbD i.val = true →
      lb.getLsbD i.val = rb.getLsbD i.val := by
    intro hml hmr
    exact hc i _ _ ((word_cube_some_iff lm lb i _).2 ⟨hml, rfl⟩)
      ((word_cube_some_iff rm rb i _).2 ⟨hmr, rfl⟩)
  simpa only [wordCube, join, BitVec.getLsbD_or] using
    word_join_bit (lm.getLsbD i.val) (lb.getLsbD i.val)
      (rm.getLsbD i.val) (rb.getLsbD i.val) (hl i) (hr i) same

/-- For normalized cubes, the mask and bit ORs encode exactly the compatible join. -/
theorem word_intersection_iff (lm lb rm rb assignment : BitVec n)
    (hl : MaskNormalized lm lb) (hr : MaskNormalized rm rb)
    (hc : ((lb ^^^ rb) &&& (lm &&& rm)) = 0) :
    (((assignment ^^^ (lb ||| rb)) &&& (lm ||| rm)) = 0) ↔
      (((assignment ^^^ lb) &&& lm) = 0) ∧ (((assignment ^^^ rb) &&& rm) = 0) := by
  have compatible := (word_compatible_iff lm lb rm rb).1 hc
  simp only [word_matches_iff, word_join_eq lm lb rm rb hl hr compatible,
    matches_join_iff compatible]

def restrictLow (cube : Cube (α ⊕ β)) : Cube α := fun i => cube (.inl i)

def restrictHigh (cube : Cube (α ⊕ β)) : Cube β := fun i => cube (.inr i)

/-- Restricting a candidate to one fixed upper shard preserves the exact lower cube. -/
theorem matches_shard_iff (cube : Cube (α ⊕ β)) (low : Assignment α)
    (high : Assignment β) :
    Matches cube (Sum.elim low high) ↔
      Matches (restrictHigh cube) high ∧ Matches (restrictLow cube) low := by
  constructor
  · intro h
    exact ⟨fun i b hi => h (.inr i) b hi, fun i b hi => h (.inl i) b hi⟩
  · rintro ⟨hh, hl⟩ i b hi
    cases i with
    | inl i => exact hl i b hi
    | inr i => exact hh i b hi

def FamilyHolds (family : List (Cube ι)) (assignment : Assignment ι) : Prop :=
  ∃ cube ∈ family, Matches cube assignment

def FamiliesHold (families : List (List (Cube ι))) (assignment : Assignment ι) : Prop :=
  ∀ family ∈ families, FamilyHolds family assignment

/-- A single filter step intersects the previous predicate with the union of its cubes. -/
def filterStep (kept : Assignment ι → Prop) (family : List (Cube ι)) :
    Assignment ι → Prop :=
  fun assignment => kept assignment ∧ FamilyHolds family assignment

def filterAll (kept : Assignment ι → Prop) (families : List (List (Cube ι))) :
    Assignment ι → Prop :=
  families.foldl filterStep kept

/-- Sieve legality is independent of the order or internal representation of the filters. -/
theorem filter_all_iff (kept : Assignment ι → Prop) (families : List (List (Cube ι)))
    (assignment : Assignment ι) :
    filterAll kept families assignment ↔ kept assignment ∧ FamiliesHold families assignment := by
  induction families generalizing kept with
  | nil => simp [filterAll, FamiliesHold]
  | cons family rest ih =>
    change filterAll (filterStep kept family) rest assignment ↔ _
    rw [ih]
    constructor
    · rintro ⟨⟨hk, hh⟩, ht⟩
      refine ⟨hk, ?_⟩
      intro current h
      rcases List.mem_cons.mp h with eq | tail
      · exact eq ▸ hh
      · exact ht current tail
    · rintro ⟨hk, h⟩
      exact ⟨⟨hk, h family (by simp)⟩, fun current tail => h current (by simp [tail])⟩

/-- A local projection either reads a free host arc or supplies a fixed direction. -/
def project (positions : κ → ι ⊕ Bool) (assignment : Assignment ι) : Assignment κ :=
  fun i => Sum.elim assignment id (positions i)

def AgreesOnProjected (positions : κ → ι ⊕ Bool) (left right : Assignment ι) : Prop :=
  ∀ i j, positions i = .inl j → left j = right j

theorem project_eq_of_agrees (positions : κ → ι ⊕ Bool) (left right : Assignment ι)
    (h : AgreesOnProjected positions left right) :
    project positions left = project positions right := by
  funext i
  cases hp : positions i with
  | inl j => simpa [project, hp] using h i j hp
  | inr b => simp [project, hp]

/-- If a placement remembers every free bit read by the projection, its class is stable. -/
theorem placement_class_stable (catalog : Assignment κ → σ) (positions : κ → ι ⊕ Bool)
    (placement : Cube ι) (sample completion : Assignment ι)
    (captured : ∀ i j, positions i = .inl j → placement j = some (sample j))
    (h : Matches placement completion) :
    catalog (project positions completion) = catalog (project positions sample) := by
  apply congrArg catalog
  apply project_eq_of_agrees
  intro i j hij
  exact h j (sample j) (captured i j hij)

/-- A covered host survives every family generated from a required target class. -/
theorem required_placements_survive (kept : Assignment ι → Prop)
    (families : List (List (Cube ι))) (assignment : Assignment ι)
    (hkept : kept assignment)
    (complete : ∀ family ∈ families, ∃ cube ∈ family, Matches cube assignment) :
    filterAll kept families assignment :=
  (filter_all_iff kept families assignment).2 ⟨hkept, complete⟩

/-- The six permutations of the three outside labels. -/
def at3 (a b c : Fin 3) (i : Fin 3) : Fin 3 :=
  if i = 0 then a else if i = 1 then b else c

def perm3 (p : Fin 6) : Fin 3 → Fin 3 :=
  match p.val with
  | 0 => at3 0 1 2
  | 1 => at3 0 2 1
  | 2 => at3 1 0 2
  | 3 => at3 1 2 0
  | 4 => at3 2 0 1
  | _ => at3 2 1 0

theorem perm3_injective : ∀ p : Fin 6, ∀ i j : Fin 3, perm3 p i = perm3 p j → i = j := by
  decide

theorem perm3_surjective : ∀ p : Fin 6, ∀ j : Fin 3, ∃ i : Fin 3, perm3 p i = j := by
  decide

def outsideArc3 (ab ac bc : Bool) (i j : Fin 3) : Bool :=
  match i.val, j.val with
  | 0, 1 => ab
  | 0, 2 => ac
  | 1, 2 => bc
  | 1, 0 => !ab
  | 2, 0 => !ac
  | 2, 1 => !bc
  | _, _ => false

def outsideTrace3 (a b c : Bool) (i : Fin 3) : Bool :=
  if i = 0 then a else if i = 1 then b else c

abbrev normalizedCycleTrace (a b c : Bool) : Prop :=
  (a, b, c) = (false, false, false) ∨
  (a, b, c) = (true, false, false) ∨
  (a, b, c) = (true, true, false) ∨
  (a, b, c) = (true, true, true)

/-- Exact coverage of the T, C000, C100, C110, and C111 outside normal forms. -/
theorem normalize_outside_three :
    ∀ ab ac bc a b c : Bool, ∃ p : Fin 6,
      let d := outsideArc3 ab ac bc
      let t := outsideTrace3 a b c
      let x := perm3 p 0
      let y := perm3 p 1
      let z := perm3 p 2
      (d x y = true ∧ d x z = true ∧ d y z = true) ∨
      (d x y = true ∧ d x z = false ∧ d y z = true ∧
        normalizedCycleTrace (t x) (t y) (t z)) := by
  decide

theorem normalize_outside_two : ∀ b : Bool, ∃ swap : Bool,
    (if swap then !b else b) = true := by
  decide

def paleyArc (u v : Fin 7) : Bool :=
  let d := (v.val + 7 - u.val) % 7
  d == 1 || d == 2 || d == 4

def carouselArc (u v : Fin 7) : Bool :=
  let d := (v.val + 7 - u.val) % 7
  d == 1 || d == 2 || d == 3

def reverseLabel (u : Fin 7) : Fin 7 :=
  ⟨(7 - u.val) % 7, Nat.mod_lt _ (by decide)⟩

/-- Negating the labels turns each of the two cyclic anchors into its converse. -/
theorem anchor_converse : ∀ u v : Fin 7,
    paleyArc (reverseLabel u) (reverseLabel v) = paleyArc v u ∧
    carouselArc (reverseLabel u) (reverseLabel v) = carouselArc v u := by
  decide

theorem reverse_label_involutive : ∀ v : Fin 7, reverseLabel (reverseLabel v) = v := by
  decide

private theorem paley_source_has_triangle : ∀ s : Fin 7,
    paleyArc s (s + 1) = true ∧ paleyArc s (s + 2) = true ∧ paleyArc s (s + 4) = true ∧
    paleyArc (s + 1) (s + 2) = true ∧ paleyArc (s + 2) (s + 4) = true ∧
    paleyArc (s + 4) (s + 1) = true := by
  decide

private theorem paley_source_after_two_deletions : ∀ a b : Fin 7, a ≠ b →
    ∃ s : Fin 7,
      s ≠ a ∧ s ≠ b ∧
      s + 1 ≠ a ∧ s + 1 ≠ b ∧
      s + 2 ≠ a ∧ s + 2 ≠ b ∧
      s + 4 ≠ a ∧ s + 4 ≠ b := by
  decide

private theorem carousel_no_dominated_triangle : ∀ s x y z : Fin 7,
    (carouselArc s x && carouselArc s y && carouselArc s z &&
      carouselArc x y && carouselArc y z && carouselArc z x) = false := by
  decide

/-- No induced map from any five Paley vertices to carousel vertices preserves all arcs. -/
theorem paley_carousel_no_common_five (a b : Fin 7) (distinct : a ≠ b) (map : Fin 7 → Fin 7)
    (preserves : ∀ u v : Fin 7, u ≠ a → u ≠ b → v ≠ a → v ≠ b →
      paleyArc u v = carouselArc (map u) (map v)) : False := by
  obtain ⟨s, hsa, hsb, hxa, hxb, hya, hyb, hza, hzb⟩ :=
    paley_source_after_two_deletions a b distinct
  obtain ⟨hsx, hsy, hsz, hxy, hyz, hzx⟩ := paley_source_has_triangle s
  have noCycle := carousel_no_dominated_triangle (map s) (map (s + 1)) (map (s + 2)) (map (s + 4))
  simp only [← preserves _ _ hsa hsb hxa hxb, ← preserves _ _ hsa hsb hya hyb,
    ← preserves _ _ hsa hsb hza hzb, ← preserves _ _ hxa hxb hya hyb,
    ← preserves _ _ hya hyb hza hzb, ← preserves _ _ hza hzb hxa hxb,
    hsx, hsy, hsz, hxy, hyz, hzx, Bool.and_true, Bool.true_eq_false] at noCycle

/-- Two actual host occurrences cannot share all five labels left after two deletions. -/
theorem paley_carousel_host_overlap (host : Tournament n) (p c : Fin 7 → Fin n)
    (hp : ∀ u v, paleyArc u v = host.arc (p u) (p v))
    (hc : ∀ u v, carouselArc u v = host.arc (c u) (c v))
    (a b : Fin 7) (distinct : a ≠ b)
    (hshared : ∀ u : Fin 7, u ≠ a → u ≠ b → ∃ v : Fin 7, c v = p u) : False := by
  classical
  let map (u : Fin 7) : Fin 7 :=
    if ok : u ≠ a ∧ u ≠ b then Classical.choose (hshared u ok.1 ok.2) else 0
  have follows (u : Fin 7) (ha : u ≠ a) (hb : u ≠ b) : c (map u) = p u := by
    simpa only [map, dite_eq_left (And.intro ha hb)] using Classical.choose_spec (hshared u ha hb)
  apply paley_carousel_no_common_five a b distinct map
  intro u v hua hub hva hvb
  rw [hp, hc, follows u hua hub, follows v hva hvb]

/-- Reverse all orientations while keeping the labels fixed. -/
def converse (host : Tournament n) : Tournament n where
  arc u v := host.arc v u
  loopless := host.loopless
  oriented u v distinct := host.oriented v u distinct.symm

theorem converse_universal_iff (host : Tournament n) :
    Universal k (converse host) ↔ Universal k host := by
  constructor <;> intro h pattern <;> obtain ⟨map, hm, hArc⟩ := h (converse pattern)
  · exact ⟨map, hm, fun u v => hArc v u⟩
  · exact ⟨map, hm, fun u v => hArc v u⟩

/-- A bijective label change preserves universality. -/
theorem universal_induced_iff (host : Tournament n) (f : Fin n → Fin n)
    (injective : Function.Injective f) (surjective : Function.Surjective f) :
    Universal k (host.induced f injective) ↔ Universal k host := by
  classical
  constructor
  · intro h pattern
    obtain ⟨map, hm, hArc⟩ := h pattern
    exact ⟨fun v => f (map v), fun _ _ equal => hm (injective equal), hArc⟩
  · intro h pattern
    obtain ⟨map, hm, hArc⟩ := h pattern
    let inverse (v : Fin n) : Fin n := Classical.choose (surjective v)
    have cancel (v : Fin n) : f (inverse v) = v := Classical.choose_spec (surjective v)
    refine ⟨fun v => inverse (map v), ?_, ?_⟩
    · intro u v equal
      apply hm
      simpa only [cancel] using congrArg f equal
    · intro u v
      change pattern.arc u v = host.arc (f (inverse (map u))) (f (inverse (map v)))
      simpa only [cancel] using hArc u v

/-- Extend a permutation of the outside labels by fixing the entire anchor union. -/
def extendOutside (inside : Nat) (f : Fin width → Fin width) :
    Fin (inside + width) → Fin (inside + width) :=
  Fin.addCases (Fin.castAdd width) (fun v => Fin.natAdd inside (f v))

theorem extend_outside_head (inside : Nat) (f : Fin width → Fin width) (v : Fin inside) :
    extendOutside inside f (Fin.castAdd width v) = Fin.castAdd width v :=
  Fin.addCases_left v

theorem extend_outside_tail (inside : Nat) (f : Fin width → Fin width) (v : Fin width) :
    extendOutside inside f (Fin.natAdd inside v) = Fin.natAdd inside (f v) :=
  Fin.addCases_right v

theorem extend_outside_inverse (inside : Nat) (f g : Fin width → Fin width)
    (h : Function.LeftInverse f g) :
    Function.LeftInverse (extendOutside inside f) (extendOutside inside g) := by
  intro v
  refine Fin.addCases ?_ ?_ v
  · intro v
    simp only [extend_outside_head]
  · intro v
    rw [extend_outside_tail, extend_outside_tail, h v]

theorem extend_outside_bijective (inside : Nat) (f : Fin width → Fin width)
    (hi : Function.Injective f) (hs : Function.Surjective f) :
    Function.Injective (extendOutside inside f) ∧ Function.Surjective (extendOutside inside f) := by
  classical
  let g (v : Fin width) : Fin width := Classical.choose (hs v)
  have hfg : Function.LeftInverse f g := fun v => Classical.choose_spec (hs v)
  have hgf : Function.LeftInverse g f := fun v => hi (hfg (f v))
  exact ⟨(extend_outside_inverse inside g f hgf).injective,
    fun v => ⟨extendOutside inside g v, extend_outside_inverse inside f g hfg v⟩⟩

def perm2 (swap : Bool) (v : Fin 2) : Fin 2 :=
  if swap then 1 - v else v

private theorem perm2_injective : ∀ swap : Bool, ∀ i j : Fin 2, perm2 swap i = perm2 swap j → i = j := by
  decide

private theorem perm2_surjective : ∀ swap : Bool, ∀ j : Fin 2, ∃ i : Fin 2, perm2 swap i = j := by
  decide

/-- With two outside labels, their single arc can always be fixed without touching anchors. -/
theorem normalize_host_outside_two (host : Tournament (inside + 2)) :
    ∃ f : Fin (inside + 2) → Fin (inside + 2),
      (Function.Injective f ∧ Function.Surjective f) ∧
      (∀ v : Fin inside, f (Fin.castAdd 2 v) = Fin.castAdd 2 v) ∧
      host.arc (f (Fin.natAdd inside (0 : Fin 2))) (f (Fin.natAdd inside (1 : Fin 2))) = true := by
  let u := Fin.natAdd inside (0 : Fin 2)
  let v := Fin.natAdd inside (1 : Fin 2)
  have ne : v ≠ u := by
    intro equal
    have h := congrArg Fin.val equal
    simp [u, v, Fin.val_natAdd] at h
  obtain ⟨swap, normal⟩ := normalize_outside_two (host.arc u v)
  refine ⟨extendOutside inside (perm2 swap),
    extend_outside_bijective inside _ (perm2_injective swap) (perm2_surjective swap),
    extend_outside_head inside _, ?_⟩
  cases swap
  · rw [extend_outside_tail, extend_outside_tail]
    change host.arc u v = true
    simpa using normal
  · rw [extend_outside_tail, extend_outside_tail]
    change host.arc v u = true
    rw [host.oriented v u ne]
    simpa using normal

private theorem fin3_cases : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by
  decide

private theorem nat_add_ne (inside : Nat) {i j : Fin 3} (h : i ≠ j) :
    Fin.natAdd inside i ≠ Fin.natAdd inside j := by
  intro eq
  apply h
  apply Fin.ext
  have hv := congrArg Fin.val eq
  simp only [Fin.val_natAdd] at hv
  omega

private theorem arcs_on_outside (host : Tournament (inside + 3)) (i j : Fin 3) :
    host.arc (Fin.natAdd inside i) (Fin.natAdd inside j) =
      outsideArc3
        (host.arc (Fin.natAdd inside (0 : Fin 3)) (Fin.natAdd inside (1 : Fin 3)))
        (host.arc (Fin.natAdd inside (0 : Fin 3)) (Fin.natAdd inside (2 : Fin 3)))
        (host.arc (Fin.natAdd inside (1 : Fin 3)) (Fin.natAdd inside (2 : Fin 3))) i j := by
  rcases fin3_cases i with eq | eq | eq <;> subst i
  all_goals rcases fin3_cases j with eq | eq | eq <;> subst j
  all_goals first
  | rfl
  | exact host.loopless _
  | exact host.oriented _ _ (nat_add_ne inside (by decide))

private theorem traces_on_outside (host : Tournament (inside + 3)) (origin : Fin inside) (i : Fin 3) :
    host.arc (Fin.castAdd 3 origin) (Fin.natAdd inside i) =
      outsideTrace3
        (host.arc (Fin.castAdd 3 origin) (Fin.natAdd inside (0 : Fin 3)))
        (host.arc (Fin.castAdd 3 origin) (Fin.natAdd inside (1 : Fin 3)))
        (host.arc (Fin.castAdd 3 origin) (Fin.natAdd inside (2 : Fin 3))) i := by
  rcases fin3_cases i with eq | eq | eq <;> subst i <;> rfl

/-- The actual host admits an outside normal form with all anchor labels fixed. -/
theorem normalize_host_outside_three (host : Tournament (inside + 3)) (origin : Fin inside) :
    ∃ f : Fin (inside + 3) → Fin (inside + 3),
      (Function.Injective f ∧ Function.Surjective f) ∧
      (∀ v : Fin inside, f (Fin.castAdd 3 v) = Fin.castAdd 3 v) ∧
      let x := f (Fin.natAdd inside (0 : Fin 3))
      let y := f (Fin.natAdd inside (1 : Fin 3))
      let z := f (Fin.natAdd inside (2 : Fin 3))
      let o := f (Fin.castAdd 3 origin)
      (host.arc x y = true ∧ host.arc x z = true ∧ host.arc y z = true) ∨
      (host.arc x y = true ∧ host.arc x z = false ∧ host.arc y z = true ∧
        normalizedCycleTrace (host.arc o x) (host.arc o y) (host.arc o z)) := by
  obtain ⟨p, normal⟩ := normalize_outside_three
    (host.arc (Fin.natAdd inside (0 : Fin 3)) (Fin.natAdd inside (1 : Fin 3)))
    (host.arc (Fin.natAdd inside (0 : Fin 3)) (Fin.natAdd inside (2 : Fin 3)))
    (host.arc (Fin.natAdd inside (1 : Fin 3)) (Fin.natAdd inside (2 : Fin 3)))
    (host.arc (Fin.castAdd 3 origin) (Fin.natAdd inside (0 : Fin 3)))
    (host.arc (Fin.castAdd 3 origin) (Fin.natAdd inside (1 : Fin 3)))
    (host.arc (Fin.castAdd 3 origin) (Fin.natAdd inside (2 : Fin 3)))
  refine ⟨extendOutside inside (perm3 p),
    extend_outside_bijective inside _ (perm3_injective p) (perm3_surjective p),
    extend_outside_head inside _, ?_⟩
  simpa only [extend_outside_head, extend_outside_tail,
    arcs_on_outside host (perm3 p 0) (perm3 p 1), arcs_on_outside host (perm3 p 0) (perm3 p 2),
    arcs_on_outside host (perm3 p 1) (perm3 p 2), traces_on_outside host origin (perm3 p 0),
    traces_on_outside host origin (perm3 p 1), traces_on_outside host origin (perm3 p 2)] using normal

end TournamentUniversal.Lower
