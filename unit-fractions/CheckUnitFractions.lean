import FanoVolume
import PolynomialCovers
open CriticalGroups FanoMultiplicity FanoVolume PolynomialCovers

/- Load all four proofs and check the exact propositions listed in the papers. -/

theorem graphAnalyticCheck : CriticalCyclicGoal := by
  exact ⟨curtiss, cyclic_core⟩

theorem multiplicityAnalyticCheck : FanoMultiplicityGoal := by
  exact even_bound

theorem volumeAnalyticCheck : FanoVolumeGoal := by
  exact ⟨volume_bound, triangle⟩

theorem polynomialCoverCheck : PolynomialCoversGoal := by
  exact ⟨three_large, one_step⟩

#print axioms graphAnalyticCheck
#print axioms multiplicityAnalyticCheck
#print axioms volumeAnalyticCheck
#print axioms polynomialCoverCheck
