import CriticalFK.P51CylinderCovariance

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P51
open S01

theorem cylinderLebesgue_null {N : Set ℂ} (hN : MeasurableSet N)
    (hsub : N ⊆ points deletedPlane) (hz : cylinderLebesgue N = 0) : volume N = 0 := by
  have hac : volume.restrict (points deletedPlane) ≪ cylinderLebesgue := by
    apply withDensity_absolutelyContinuous'
    · exact (measurable_norm.pow_const (-2 : ℝ)).ennreal_ofReal.aemeasurable
    · filter_upwards [ae_restrict_mem deletedPlane.isOpen.measurableSet] with z hz
      exact ne_of_gt (ENNReal.ofReal_pos.mpr
        (Real.rpow_pos_of_pos (norm_pos_iff.mpr ((P50.mem_deleted z).mp hz)) _))
  simpa only [Measure.restrict_apply hN, inter_eq_left.mpr hsub] using hac hz

theorem cylinderLebesgue_compact {K : Set ℂ} (hK : IsCompact K)
    (hsub : K ⊆ points deletedPlane) : IsFiniteMeasure (cylinderLebesgue.restrict K) := by
  have hc : ContinuousOn (fun z : ℂ => ‖z‖ ^ (-2 : ℝ)) K :=
    continuous_norm.continuousOn.rpow_const fun z hz => Or.inl
      (norm_ne_zero_iff.mpr ((P50.mem_deleted z).mp (hsub hz)))
  have hi : IntegrableOn (fun z : ℂ => ‖z‖ ^ (-2 : ℝ)) K volume := hc.integrableOn_compact hK
  have he : cylinderLebesgue.restrict K =
      (volume.restrict K).withDensity (fun z : ℂ => ENNReal.ofReal (‖z‖ ^ (-2 : ℝ))) := by
    rw [cylinderLebesgue, restrict_withDensity hK.measurableSet,
      Measure.restrict_restrict hK.measurableSet, inter_eq_left.mpr hsub]
  rw [he]
  apply isFiniteMeasure_withDensity
  rw [← ofReal_integral_eq_lintegral_ofReal hi
    (ae_of_all _ fun z => Real.rpow_nonneg (norm_nonneg z) _)]
  exact ENNReal.ofReal_ne_top

end CriticalFK.P51
