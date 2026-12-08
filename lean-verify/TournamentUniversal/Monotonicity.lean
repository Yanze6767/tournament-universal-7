import TournamentUniversal.Patterns

namespace TournamentUniversal

/-- Appending a vertex preserves every induced tournament already present. -/
theorem embeds_extend (host : Tournament n) (new : Fin n → Bool) :
    Embeds host (extend host new) := by
  refine ⟨Fin.castSucc, ?_, ?_⟩
  · intro a b h
    apply Fin.ext
    exact congrArg (fun i : Fin (n + 1) => i.val) h
  · intro u v
    change host.arc u v = extensionArc host new u.castSucc v.castSucc
    simp [extensionArc]

theorem exists_universal_of_le (h : n ≤ m) :
    (∃ host : Tournament n, Universal k host) →
    ∃ host : Tournament m, Universal k host := by
  induction h with
  | refl => exact id
  | @step m h previous =>
    intro existsHost
    obtain ⟨host, all⟩ := previous existsHost
    let new : Fin m → Bool := fun _ => false
    exact ⟨extend host new, fun pattern => (all pattern).trans (embeds_extend host new)⟩

/-- Excluding one host order also excludes all smaller orders. -/
theorem no_universal_of_le (h : n ≤ m)
    (exclusion : ¬ ∃ host : Tournament m, Universal k host) :
    ¬ ∃ host : Tournament n, Universal k host := by
  exact fun existsHost => exclusion (exists_universal_of_le h existsHost)

def MinimumOrder (k n : Nat) : Prop :=
  (∃ host : Tournament n, Universal k host) ∧
  ∀ m, m < n → ¬ ∃ host : Tournament m, Universal k host

end TournamentUniversal
