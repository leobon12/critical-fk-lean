import CriticalFK.F04FixedJumps
import CriticalFK.F04CauchyOperator

/-! # Continuity in time of bounded weighted expectations. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace CriticalFK.F04.Markov

theorem raw_ae_continuousAt {P : Measure CadlagPath} (hP : IsCauchyPairLaw P) (t : ℝ≥0) :
    ∀ᵐ w ∂P, ContinuousAt w.val t := by
  letI := hP.1
  filter_upwards [Jumps.no_fixed_jump hP.2.1 t, Jumps.no_fixed_jump hP.2.2.1 t] with w hL hR
  have hcL : IsCadlag (fun s => (w.val s).1) := w.property.continuous_comp continuous_fst
  have hcR : IsCadlag (fun s => (w.val s).2) := w.property.continuous_comp continuous_snd
  have hL' : ContinuousAt (fun s => (w.val s).1) t := by
    apply continuousAt_iff_continuous_left'_right'.mpr
    refine ⟨?_, hcL.isRightContinuous t⟩
    simpa only [ContinuousWithinAt, hL] using hcL.tendsto_nhdsLT_leftLim t
  have hR' : ContinuousAt (fun s => (w.val s).2) t := by
    apply continuousAt_iff_continuous_left'_right'.mpr
    refine ⟨?_, hcR.isRightContinuous t⟩
    simpa only [ContinuousWithinAt, hR] using hcR.tendsto_nhdsLT_leftLim t
  exact hL'.prodMk hR'

theorem continuous_raw_expectation {P : Measure CadlagPath} (hP : IsCauchyPairLaw P)
    {W : CadlagPath → ℝ} (hW : Measurable W) {B : ℝ} (hB : ∀ w, |W w| ≤ B)
    {f : (ℝ × ℝ) → ℝ} (hf : Continuous f) {C : ℝ} (hC : ∀ z, |f z| ≤ C) (z : ℝ × ℝ) :
    Continuous (fun t : ℝ≥0 => ∫ w, W w * f (z + w.val t) ∂P) := by
  letI := hP.1
  rw [continuous_iff_continuousAt]
  intro t
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => B * C)
  · exact Eventually.of_forall fun u =>
      (hW.mul (hf.measurable.comp (measurable_const.add
        ((measurable_pi_apply u).comp measurable_subtype_coe)))).aestronglyMeasurable
  · exact Eventually.of_forall fun u => ae_of_all _ fun w => by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hB w) (hC _) (abs_nonneg _) ((abs_nonneg _).trans (hB w))
  · exact integrable_const _
  · filter_upwards [raw_ae_continuousAt hP t] with w hw
    exact ((hf.continuousAt.comp (continuousAt_const.add hw)).tendsto).const_mul (W w)

#print axioms raw_ae_continuousAt
#print axioms continuous_raw_expectation

end CriticalFK.F04.Markov
