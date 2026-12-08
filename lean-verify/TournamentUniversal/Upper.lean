import TournamentUniversal.UpperData

namespace TournamentUniversal

open UpperData

set_option maxRecDepth 32768
set_option maxHeartbeats 0

/-- The explicit order-14 tournament of Verma, arXiv:2610.06891v2, Table 1. -/
def known14 : Tournament 14 :=
  coded 14 hostCode

private theorem positiveOrder14 : 0 < 14 := by decide

private def Checks : Prop :=
  stepCheck 0 codes0 codes1 step0 = true ∧
  stepCheck 1 codes1 codes2 step1 = true ∧
  stepCheck 2 codes2 codes3 step2 = true ∧
  stepCheck 3 codes3 codes4 step3 = true ∧
  stepCheck 4 codes4 codes5 step4 = true ∧
  stepCheck 5 codes5 codes6 step5 = true ∧
  stepCheck 6 codes6 codes7 step6 = true ∧
  hostCheck 7 codes7 known14 positiveOrder14 hostMaps = true

/-- Only this finite data check uses the compiled evaluator. -/
private theorem checksPass : Checks := by
  unfold Checks
  decide +native

/-- A mechanically verified witness to the upper bound `t(7) ≤ 14`. -/
theorem known14_universal : Universal 7 known14 := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, hHost⟩ := checksPass
  have cover1 := catalogueStepChecked emptyCatalogueCovers h0
  have cover2 := catalogueStepChecked cover1 h1
  have cover3 := catalogueStepChecked cover2 h2
  have cover4 := catalogueStepChecked cover3 h3
  have cover5 := catalogueStepChecked cover4 h4
  have cover6 := catalogueStepChecked cover5 h5
  have cover7 := catalogueStepChecked cover6 h6
  exact certifiedUniversal cover7 hHost

theorem exists_universal14 : ∃ t : Tournament 14, Universal 7 t :=
  ⟨known14, known14_universal⟩

#print axioms known14_universal

end TournamentUniversal
