import CriticalFK.P189Proper
import CriticalFK.P170Cut
import CriticalFK.S49Statements4

/-! P624: the pair law is sigma-finite, including the fallback in its definition. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Classical

namespace CriticalFK.P624
open S04 S08

/-- The first marginal is the sigma-finite parameter law. The fallback law is zero. -/
theorem quantumPair_sigmaFinite (C : ℝ) : SigmaFinite (quantumPairLaw 2 C) := by
  by_cases hex : ∃ K, IsDiskAreaKernel 2 K
  · have h : IsDiskAreaKernel 2 (diskAreaKernel 2) := by
      rw [show diskAreaKernel 2 = hex.choose from dite_eq_left hex]
      exact hex.choose_spec
    have hm := (P170.quantumPair_ae (C := C) (by norm_num [shape]) h).1
    have : SigmaFinite (palmParameterLaw (shape 2) C) := by
      rw [P189.shape_two]
      exact P189.palm_sigma C
    exact SigmaFinite.of_map _ measurable_fst.aemeasurable (by rw [hm]; infer_instance)
  · have e : diskAreaKernel 2 = fun _ _ => 0 := dite_eq_right hex
    have : quantumPairLaw 2 C = 0 := by simp [quantumPairLaw, matchedPairLaw, e]
    rw [this]
    infer_instance

private theorem measurable_smul_measure {X : Type} [MeasurableSpace X]
    {c : X → ℝ≥0∞} {μ : X → Measure ℂ} (hc : Measurable c) (hμ : Measurable μ) :
    Measurable fun x => c x • μ x := by
  refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
  exact hc.mul ((Measure.measurable_coe hs).comp hμ)

/-- Scaling is measurable even at nonpositive areas and for arbitrary disk records. -/
theorem measurable_scaleDisk : Measurable fun x : ℝ × DiskState => scaleDisk x.1 x.2 := by
  unfold scaleDisk
  refine (MoT.S04C3.meas_shift measurable_snd.fst (by fun_prop)).prodMk
    (Measurable.prodMk ?_ ?_)
  · exact P91.measurable_finiteVersion.comp
      (measurable_smul_measure measurable_fst.ennreal_ofReal
        (measurable_subtype_coe.comp measurable_snd.snd.fst))
  · exact P91.measurable_finiteVersion.comp
      (measurable_smul_measure measurable_fst.sqrt.ennreal_ofReal
        (measurable_subtype_coe.comp measurable_snd.snd.snd))

theorem measurable_scalePair : Measurable fun x : ℝ × QuantumPair => scalePair x.1 x.2 := by
  unfold scalePair
  exact ((measurable_fst.sqrt.mul measurable_snd.fst.fst).prodMk
      (measurable_fst.mul measurable_snd.fst.snd)).prodMk
    (((measurable_scaleDisk.comp (measurable_fst.prodMk measurable_snd.snd.fst.fst)).prodMk
      (measurable_scaleDisk.comp (measurable_fst.prodMk measurable_snd.snd.fst.snd))).prodMk
        measurable_snd.snd.snd)

end CriticalFK.P624
