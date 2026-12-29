import CriticalFK.P59Basic
import CriticalFK.P59Probability
import IGBlueprint.Lib.N25_2GffLaw

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P59
open S31

lemma diskLaw_probability (z : ℂ) (r : ℝ) : IsProbabilityMeasure (S01.diskLaw z r) :=
  Lib.N25_2.isProbabilityMeasure_gffLaw
    (LQGMetric.zbAdmissible_of_isBounded Metric.isBounded_ball) locallyIntegrableOn_zero

/-- The common candidate contains the SH normalization. Its finite probability
limit also forces the unnormalized additive mass to vanish. -/
theorem E3_SH_from_inputs (hE : CriticalFK.S31.E1_Existence) : CriticalFK.S31.E3_SH := by
  intro z r hr K hK hKD f hf
  letI := diskLaw_probability z r
  have hSH := ((diskCandidate_diskChaos hE hr).2.2 K hK hKD f hf).2.2.1
  refine ⟨fun T => (measurable_addMass (U := S01.diskWindow z r) 0 T f).aemeasurable,
    hSH, ?_⟩
  have hzero := inMeasure_mul_vanishing
    (fun T => (measurable_addMass (U := S01.diskWindow z r) 0 T f).aemeasurable.const_mul
      (Real.sqrt T)) hSH (tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop)
  refine TendstoInMeasure.congr' ?_ (Filter.Eventually.of_forall fun _ => rfl) hzero
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  exact Filter.Eventually.of_forall fun h => by
    dsimp
    rw [← mul_assoc, inv_mul_cancel₀ (Real.sqrt_pos.2 hT).ne', one_mul]

end CriticalFK.P59
