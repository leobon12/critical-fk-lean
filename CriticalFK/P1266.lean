import CriticalFK.P1266Averages
import CriticalFK.P1266Outline

/-! P1266: stationarity of every actual joint tangent extraction. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped Classical ENNReal
namespace CriticalFK.P1266

lemma finite_shift_estimate : FiniteShiftEstimate := by
  intro c buffers s interval n f
  let E := I01.mainExperiment c buffers s interval
  let P := S20.liftedLaw c E n
  let R := S20.shiftedTangentReading c E n
  let T : I01.MainTangentArray c.moment → I01.MainTangentArray c.moment :=
    fun w h => w (h + 1)
  have hR : Measurable R := P511.shiftedReading_measurable c buffers s interval n
  have hT : Continuous T := continuous_pi fun h => continuous_apply (h + 1)
  have hP : P univ ≤ 1 := lift_mass_le_one _ _ _ _
    (fun t => I01.mainBad_measurable c buffers (s n) (interval n) t)
  have heq : ∀ z, T (R z) = R (z.1, z.2 + 1) := by
    intro z
    funext h
    simp only [T, R, S20.shiftedTangentReading]
    congr 2
    omega
  change ‖(∫ w, f (T w) ∂(S20.typicalLaw c E n).map R) -
    ∫ w, f w ∂(S20.typicalLaw c E n).map R‖ ≤ _
  rw [integral_map (f := fun w => f (T w)) hR.aemeasurable
      (f.continuous.comp hT).aestronglyMeasurable,
    integral_map hR.aemeasurable f.continuous.aestronglyMeasurable]
  simp_rw [heq]
  exact prod_uniform_shift_bound P hP _ _ (fun z => f (R z))
    (f.continuous.measurable.comp hR) ‖f‖ (norm_nonneg _)
    (fun z => f.norm_coe_le_norm (R z))

/-- Uniform logarithmic averaging makes every joint weak limit shift invariant. -/
theorem Gap6_of : CriticalFK.P511.Gap6 :=
  Gap6_from_estimate finite_shift_estimate

end CriticalFK.P1266
