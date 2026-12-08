import TournamentUniversal.Core

namespace TournamentUniversal

/-- The upper-triangle bit at `u * n + v` represents the arc `u → v`. -/
def codedArc (n code : Nat) (u v : Fin n) : Bool :=
  if u < v then code.testBit (u.val * n + v.val)
  else if v < u then !(code.testBit (v.val * n + u.val))
  else false

def coded (n code : Nat) : Tournament n where
  arc := codedArc n code
  loopless v := by simp [codedArc]
  oriented u v huv := by
    rcases Fin.lt_or_lt_of_ne huv with h | h
    · have h' : ¬v < u := by omega
      simp [codedArc, h, h']
    · have h' : ¬u < v := by omega
      simp [codedArc, h, h']

/-- A relabeling with an explicit two-sided inverse. -/
def Isomorphic (a b : Tournament n) : Prop :=
  ∃ f g : Fin n → Fin n, (∀ v, g (f v) = v) ∧ (∀ v, f (g v) = v) ∧
    (∀ u v, a.arc u v = b.arc (f u) (f v))

namespace Isomorphic

theorem trans {a b c : Tournament n} (hab : Isomorphic a b) (hbc : Isomorphic b c) :
    Isomorphic a c := by
  obtain ⟨f, fInv, hLeftF, hRightF, hArcF⟩ := hab
  obtain ⟨g, gInv, hLeftG, hRightG, hArcG⟩ := hbc
  refine ⟨fun v => g (f v), fun v => fInv (gInv v), ?_, ?_, ?_⟩
  · intro v
    simp [hLeftF, hLeftG]
  · intro v
    simp [hRightF, hRightG]
  · intro u v
    exact (hArcF u v).trans (hArcG (f u) (f v))

theorem embeds {a b : Tournament n} (hab : Isomorphic a b) : Embeds a b := by
  obtain ⟨f, g, hLeft, _, hArc⟩ := hab
  refine ⟨f, ?_, hArc⟩
  intro u v h
  simpa only [hLeft] using congrArg g h

end Isomorphic

def extensionArc (t : Tournament n) (new : Fin n → Bool) :
    Fin (n + 1) → Fin (n + 1) → Bool :=
  Fin.lastCases (Fin.lastCases false (fun v => !(new v)))
    (fun u => Fin.lastCases (new u) (t.arc u))

/-- Add the last vertex, with `new u` giving `u → last`. -/
def extend (t : Tournament n) (new : Fin n → Bool) : Tournament (n + 1) where
  arc := extensionArc t new
  loopless v := by
    refine Fin.lastCases ?_ (fun u => ?_) v
    · simp [extensionArc]
    · simp [extensionArc, t.loopless]
  oriented u v := by
    refine Fin.lastCases ?_ (fun i => ?_) u
    · refine Fin.lastCases ?_ (fun j => ?_) v
      · intro h
        exact (h rfl).elim
      · intro _
        simp [extensionArc]
    · refine Fin.lastCases ?_ (fun j => ?_) v
      · intro _
        simp [extensionArc]
      · intro h
        simpa [extensionArc] using t.oriented i j (fun eq => h (congrArg Fin.castSucc eq))

def withoutLast (t : Tournament (n + 1)) : Tournament n :=
  t.induced Fin.castSucc (by
    intro _ _ h
    exact Fin.castSucc_inj.mp h)

def extendMap (f : Fin n → Fin n) : Fin (n + 1) → Fin (n + 1) :=
  Fin.lastCases (Fin.last n) (fun u => (f u).castSucc)

theorem extendMap_comp {f g : Fin n → Fin n} (hg : ∀ v, g (f v) = v) (v : Fin (n + 1)) :
    extendMap g (extendMap f v) = v := by
  refine Fin.lastCases ?_ (fun u => ?_) v
  · simp [extendMap]
  · simp [extendMap, hg]

theorem extend_relabel (t : Tournament (n + 1)) (r : Tournament n)
    (h : Isomorphic (withoutLast t) r) : ∃ new, Isomorphic t (extend r new) := by
  obtain ⟨f, g, hLeft, hRight, hArc⟩ := h
  let new (u : Fin n) := t.arc (g u).castSucc (Fin.last n)
  refine ⟨new, extendMap f, extendMap g, extendMap_comp hLeft, extendMap_comp hRight, ?_⟩
  intro u v
  refine Fin.lastCases ?_ (fun i => ?_) u
  · refine Fin.lastCases ?_ (fun j => ?_) v
    · simp [extendMap, extend, extensionArc, t.loopless]
    · have hne : Fin.last n ≠ j.castSucc := (Fin.ne_of_lt j.castSucc_lt_last).symm
      simpa [extendMap, extend, extensionArc, new, hLeft] using t.oriented (Fin.last n) j.castSucc hne
  · refine Fin.lastCases ?_ (fun j => ?_) v
    · simp [extendMap, extend, extensionArc, new, hLeft]
    · simpa [extendMap, extend, extensionArc, withoutLast, Tournament.induced] using hArc i j

/-- The last vertex is the least significant bit. -/
def maskBits : (n : Nat) → Nat → Fin n → Bool
  | 0, _ => Fin.elim0
  | n + 1, code => Fin.lastCases (code % 2 == 1) (maskBits n (code / 2))

theorem maskBits_complete (f : Fin n → Bool) : ∃ code : Fin (2 ^ n), maskBits n code.val = f := by
  induction n with
  | zero =>
    refine ⟨0, ?_⟩
    funext v
    exact v.elim0
  | succ n ih =>
    obtain ⟨old, hOld⟩ := ih (fun v => f v.castSucc)
    let bit : Nat := if f (Fin.last n) then 1 else 0
    have hBit : bit < 2 := by
      cases h : f (Fin.last n) <;> simp [bit, h]
    let code := old.val * 2 + bit
    have hCode : code < 2 ^ (n + 1) := by
      have hOldBound := old.isLt
      rw [Nat.pow_succ]
      omega
    have hDiv : code / 2 = old.val := by omega
    have hMod : code % 2 = bit := by omega
    refine ⟨⟨code, hCode⟩, ?_⟩
    funext v
    refine Fin.lastCases ?_ (fun u => ?_) v
    · change maskBits (n + 1) code (Fin.last n) = f (Fin.last n)
      cases h : f (Fin.last n) <;> simp [maskBits, hMod, bit, h]
    · change maskBits (n + 1) code u.castSucc = f u.castSucc
      simp [maskBits, hDiv, hOld]

/-- Each function value is stored in a base-16 digit. Reducing modulo `n`
gives a total `Fin n` map. A certificate must still verify the full map. -/
def packedMap (n code : Nat) (v : Fin n) : Fin n :=
  ⟨(code >>> (4 * v.val) &&& 15) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt v.isLt)⟩

def checkedIso (a b : Tournament n) (code inverse : Nat) : Bool :=
  let f := packedMap n code
  let g := packedMap n inverse
  decide ((∀ v, g (f v) = v) ∧ (∀ v, f (g v) = v) ∧
    (∀ u v, a.arc u v = b.arc (f u) (f v)))

theorem checkedIso_sound {a b : Tournament n} {code inverse : Nat}
    (h : checkedIso a b code inverse = true) : Isomorphic a b :=
  ⟨packedMap n code, packedMap n inverse, of_decide_eq_true h⟩

def embeddingMap (hn : 0 < n) (code : Nat) (v : Fin k) : Fin n :=
  ⟨(code >>> (4 * v.val) &&& 15) % n, Nat.mod_lt _ hn⟩

def checkedEmbedding (a : Tournament k) (b : Tournament n) (hn : 0 < n) (code : Nat) : Bool :=
  let f : Fin k → Fin n := embeddingMap hn code
  decide ((∀ u v, f u = f v → u = v) ∧ (∀ u v, a.arc u v = b.arc (f u) (f v)))

theorem checkedEmbedding_sound {a : Tournament k} {b : Tournament n} {hn : 0 < n} {code : Nat}
    (h : checkedEmbedding a b hn code = true) : Embeds a b := by
  have valid : (∀ u v : Fin k, embeddingMap hn code u = embeddingMap hn code v → u = v) ∧
      (∀ u v, a.arc u v = b.arc (embeddingMap hn code u) (embeddingMap hn code v)) :=
    of_decide_eq_true h
  exact ⟨embeddingMap hn code, fun {_ _} => valid.1 _ _, valid.2⟩

end TournamentUniversal
