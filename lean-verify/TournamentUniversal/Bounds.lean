import TournamentUniversal.Monotonicity
import TournamentUniversal.Upper

namespace TournamentUniversal

/-- The one remaining finite-computation premise of the exact order statement. -/
theorem minimum_order7_of_no13
    (exclusion : ¬ ∃ host : Tournament 13, Universal 7 host) : MinimumOrder 7 14 := by
  refine ⟨exists_universal14, ?_⟩
  intro m hm
  have hle : m ≤ 13 := by omega
  exact no_universal_of_le hle exclusion

#print axioms minimum_order7_of_no13

end TournamentUniversal
