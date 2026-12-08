import Std

namespace TournamentUniversal

/-- An orientation of the complete graph on `Fin n`. -/
structure Tournament (n : Nat) where
  arc : Fin n → Fin n → Bool
  loopless : ∀ v, arc v v = false
  oriented : ∀ u v, u ≠ v → arc u v = !(arc v u)

/-- An induced occurrence of `pattern` in `host`. -/
def Embeds (pattern : Tournament k) (host : Tournament n) : Prop :=
  ∃ f : Fin k → Fin n, Function.Injective f ∧ ∀ u v, pattern.arc u v = host.arc (f u) (f v)

/-- Every `k`-vertex tournament occurs as an induced subtournament. -/
def Universal (k : Nat) (host : Tournament n) : Prop :=
  ∀ pattern : Tournament k, Embeds pattern host

namespace Tournament

/-- Pull back the orientation along a vertex injection. -/
def induced (host : Tournament n) (f : Fin k → Fin n) (hf : Function.Injective f) : Tournament k where
  arc u v := host.arc (f u) (f v)
  loopless v := host.loopless (f v)
  oriented u v huv := host.oriented (f u) (f v) (fun h => huv (hf h))

end Tournament

namespace Embeds

theorem refl (t : Tournament n) : Embeds t t := by
  refine ⟨id, ?_, fun _ _ => rfl⟩
  intro _ _ h
  exact h

theorem trans {a : Tournament j} {b : Tournament k} {c : Tournament n}
    (hab : Embeds a b) (hbc : Embeds b c) : Embeds a c := by
  obtain ⟨f, hf, hArcF⟩ := hab
  obtain ⟨g, hg, hArcG⟩ := hbc
  refine ⟨fun v => g (f v), ?_, fun u v => (hArcF u v).trans (hArcG (f u) (f v))⟩
  intro _ _ h
  exact hf (hg h)

end Embeds

end TournamentUniversal
