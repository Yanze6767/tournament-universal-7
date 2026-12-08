import TournamentUniversal.Patterns

namespace TournamentUniversal

structure StepMap where
  target : Nat
  forward : Nat
  inverse : Nat
  deriving Inhabited

def cataloguePattern (n : Nat) (codes : Array Nat) (i : Nat) : Tournament n :=
  coded n (codes[i]?.getD 0)

def CatalogueCovers (n : Nat) (codes : Array Nat) : Prop :=
  ∀ t : Tournament n, ∃ i : Fin codes.size, Isomorphic t (cataloguePattern n codes i.val)

theorem emptyCatalogueCovers : CatalogueCovers 0 #[0] := by
  intro _
  exact ⟨0, Fin.elim0, Fin.elim0, fun v => v.elim0, fun v => v.elim0, fun v _ => v.elim0⟩

def stepCell (n : Nat) (olds news : Array Nat) (table : Array StepMap) (i m : Nat) : Bool :=
  let w := table[i * 2 ^ n + m]?.getD default
  decide (w.target < news.size) &&
    checkedIso (extend (cataloguePattern n olds i) (maskBits n m))
      (cataloguePattern (n + 1) news w.target) w.forward w.inverse

def stepRow (n : Nat) (olds news : Array Nat) (table : Array StepMap) (i : Nat) : Bool :=
  (Array.range (2 ^ n)).all (stepCell n olds news table i)

def stepCheck (n : Nat) (olds news : Array Nat) (table : Array StepMap) : Bool :=
  (Array.range olds.size).all (stepRow n olds news table)

theorem catalogueStep {n : Nat} {olds news : Array Nat} {table : Array StepMap}
    (covered : CatalogueCovers n olds)
    (verified : ∀ i : Fin olds.size, stepRow n olds news table i.val = true) :
    CatalogueCovers (n + 1) news := by
  intro t
  obtain ⟨i, hOld⟩ := covered (withoutLast t)
  obtain ⟨new, hRelabel⟩ := extend_relabel t _ hOld
  obtain ⟨m, hMask⟩ := maskBits_complete new
  have hCell := Array.all_eq_true_iff_forall_mem.mp (verified i) m.val (Array.mem_range.mpr m.isLt)
  unfold stepCell at hCell
  have ⟨hTarget, hIso⟩ := Bool.and_eq_true_iff.mp hCell
  have h := checkedIso_sound hIso
  rw [hMask] at h
  exact ⟨⟨_, of_decide_eq_true hTarget⟩, hRelabel.trans h⟩

theorem catalogueStepChecked {n : Nat} {olds news : Array Nat} {table : Array StepMap}
    (covered : CatalogueCovers n olds) (verified : stepCheck n olds news table = true) :
    CatalogueCovers (n + 1) news :=
  catalogueStep covered (fun i => Array.all_eq_true_iff_forall_mem.mp verified i.val
    (Array.mem_range.mpr i.isLt))

def hostCheck (k : Nat) (codes : Array Nat) (host : Tournament n) (hn : 0 < n)
    (maps : Array Nat) : Bool :=
  (Array.range codes.size).all fun i =>
    checkedEmbedding (cataloguePattern k codes i) host hn (maps[i]?.getD 0)

theorem certifiedUniversal {k n : Nat} {codes : Array Nat} {host : Tournament n}
    {hn : 0 < n} {maps : Array Nat}
    (covered : CatalogueCovers k codes) (verified : hostCheck k codes host hn maps = true) :
    Universal k host := by
  intro t
  obtain ⟨i, hType⟩ := covered t
  have hMap := Array.all_eq_true_iff_forall_mem.mp verified i.val (Array.mem_range.mpr i.isLt)
  exact hType.embeds.trans (checkedEmbedding_sound hMap)

end TournamentUniversal
