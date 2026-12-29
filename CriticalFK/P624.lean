import CriticalFK.P624Measure
import CriticalFK.P624Mixture

/-! P624: all-area cuts and the measure class of positive scale mixtures. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal

namespace CriticalFK.P624
open S08

/-- All positive scale densities give equivalent laws of scaled quantum pairs. -/
theorem E5_class_of : CriticalFK.S49.E5_class :=
  U5_9_scale_class_of QuantumPair (quantumPairLaw 2 criticalPalmConstant) scalePair
    (quantumPair_sigmaFinite criticalPalmConstant) measurable_scalePair

/-- Append the independent area coordinate to the unit-area cut record. -/
theorem E5_scaled_of : CriticalFK.S49.E5_scaled := by
  rintro ⟨J, h1, h2, hV, _, _⟩ w hw
  let μ := (volume.restrict (Ioi (0 : ℝ))).withDensity w
  have hμ : SigmaFinite μ := hw.2.2
  have hq : J.map (fun r : CutRecord => r.2.1) = quantumPairLaw 2 criticalPalmConstant := by
    have he := congrArg (fun M => M.map Prod.fst) h2
    rw [Measure.map_map measurable_fst
      (measurable_snd.fst.prodMk measurable_snd.snd.snd), decoratedPairLaw,
      Measure.map_fst_prod, measure_univ, one_smul] at he
    exact he
  have hpair := quantumPair_sigmaFinite criticalPalmConstant
  have hJ : SigmaFinite J :=
    SigmaFinite.of_map _ measurable_snd.fst.aemeasurable (by rw [hq]; infer_instance)
  refine ⟨μ.prod J, ?_, ?_, ?_⟩
  · have he := (Measure.map_prod_map μ J measurable_id measurable_fst).symm
    rw [Measure.map_id, h1] at he
    exact he
  · have hmarg : (μ.prod J).map (Prod.map id (fun r : CutRecord => r.2.1)) =
        μ.prod (quantumPairLaw 2 criticalPalmConstant) := by
      simpa only [Measure.map_id, hq] using
        (Measure.map_prod_map μ J measurable_id measurable_snd.fst).symm
    rw [scaleMixture_eq_map _ _ measurable_scalePair, ← hmarg,
      Measure.map_map measurable_scalePair (measurable_id.prodMap measurable_snd.fst)]
    rfl
  · have hpos : ∀ᵐ A ∂μ, 0 < A :=
      (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioi)
    exact (Measure.quasiMeasurePreserving_fst.ae hpos).and
      (Measure.quasiMeasurePreserving_snd.ae hV)

end CriticalFK.P624
