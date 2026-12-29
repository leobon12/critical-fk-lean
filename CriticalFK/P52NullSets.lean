import CriticalFK.P52NullTransfer
import CriticalFK.P52DiskClass
import CriticalFK.P52BoundedMean
import CriticalFK.P53Covariance

noncomputable section
open MeasureTheory Set IGBlueprint
namespace CriticalFK.P52
open S01

theorem U2_5_NullSets_of (h1 : CriticalFK.S01.L2_2) :
    CriticalFK.S01.U2_5_NullSets := by
  have h2 : E2_2 := P53.E2_2_of h1
  have main : ∀ (U : Window) (P : Measure (Fld U)), IsProbabilityMeasure P →
      LocalAC U P → ∀ K : Set ℂ, IsCompact K → K ⊆ points U →
      boundedMeanMeasure P criticalChaos K ≪ volume ∧
      ∀ N : Set ℂ, MeasurableSet N → N ⊆ K → volume N = 0 →
        ∀ᵐ h ∂P, criticalChaos h N = 0 := by
    intro U P hP hAC K hK hKU
    have hn := fun (N : Set ℂ) (hN : MeasurableSet N) (_ : N ⊆ K)
      (h0 : volume N = 0) => localAC_null h1 h2 U P hP hAC hN h0
    exact ⟨boundedMeanMeasure_ac_of_fixed_null P (criticalChaos_measurable h1 U)
      hK.measurableSet hn, hn⟩
  refine ⟨?_, main⟩
  intro z r hr K hK hKU
  exact main (diskWindow z r) (diskLaw z r) (disk_probability z hr)
    (disk_localAC z hr) K hK hKU

#print axioms U2_5_NullSets_of
end CriticalFK.P52
