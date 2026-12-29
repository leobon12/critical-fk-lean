import CriticalFK.S03DefsUnits
import LQGMetric.Prob.Skorokhod
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Bounded varying-test transfer, using the proved Skorokhod representation.
The representation theorem is Billingsley, Convergence of Probability
Measures, second edition, Theorem 6.7 (pp.70–71), in its separable metric case. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology Classical
namespace CriticalFK.P163

theorem weak_bounded_varying {E : Type*} [PseudoMetricSpace E] [TopologicalSpace.SeparableSpace E]
    [MeasurableSpace E] [BorelSpace E]
    {μ : ℕ → Measure E} {ν : Measure E}
    [∀ n, IsProbabilityMeasure (μ n)] [IsProbabilityMeasure ν]
    (hw : S03.WeakLimit μ ν) {f : ℕ → E → ℝ} {g : E → ℝ}
    (hf : ∀ n, Measurable (f n)) (hg : Measurable g)
    (C : ℝ) (hb : ∀ n x, ‖f n x‖ ≤ C)
    (hc : ∀ᵐ x ∂ν, ∀ y : ℕ → E, Tendsto y atTop (𝓝 x) →
      Tendsto (fun n => f n (y n)) atTop (𝓝 (g x))) :
    Tendsto (fun n => ∫ x, f n x ∂μ n) atTop (𝓝 (∫ x, g x ∂ν)) := by
  have hlim : Tendsto (β := MeasureTheory.ProbabilityMeasure E)
      (fun n => ⟨μ n, inferInstance⟩) atTop (𝓝 ⟨ν, inferInstance⟩) :=
    ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr hw.2.2
  obtain ⟨D⟩ := LQGMetric.exists_skData hlim
  change LQGMetric.SkData ν μ at D
  let Q := D.prob
  let Y := D.X'
  let Ylim : LQGMetric.SkΩ E → E := fun ω => ω.1 none
  have hY := D.measurable_X'
  have hYlim : Measurable Ylim := (measurable_pi_apply _).comp measurable_fst
  have hlaw := D.map_X'
  have hlimlaw : Q.map Ylim = ν := by
    ext A hA
    rw [Measure.map_apply hYlim hA]
    exact D.prob_coord none hA
  have hgood : ∀ᵐ ω ∂Q, ω ∈ D.good := by
    simpa only [mem_compl_iff, not_not] using
      measure_eq_zero_iff_ae_notMem.mp D.prob_good_compl
  have hbad : ∀ᵐ ω ∂Q, ω ∉ D.bad := measure_eq_zero_iff_ae_notMem.mp D.prob_bad
  have ha : ∀ᵐ ω ∂Q, Tendsto (fun n => f n (Y n ω)) atTop (𝓝 (g (Ylim ω))) := by
    rw [← hlimlaw] at hc
    filter_upwards [ae_of_ae_map hYlim.aemeasurable hc, hgood, hbad] with ω hω hg hb
    exact hω _ (D.tendsto_X' hg hb)
  have ht := tendsto_integral_of_dominated_convergence (fun _ : LQGMetric.SkΩ E => C)
    (fun n => ((hf n).comp (hY n)).aestronglyMeasurable)
    (integrable_const C) (fun n => Eventually.of_forall fun ω => hb n (Y n ω)) ha
  have hn : ∀ n, (∫ ω, f n (Y n ω) ∂Q) = ∫ x, f n x ∂μ n := by
    intro n
    rw [← hlaw n, integral_map (hY n).aemeasurable (hf n).aestronglyMeasurable]
  have he : (∫ ω, g (Ylim ω) ∂Q) = ∫ x, g x ∂ν := by
    rw [← hlimlaw, integral_map hYlim.aemeasurable hg.aestronglyMeasurable]
  change Tendsto (fun n => ∫ ω, f n (Y n ω) ∂Q) atTop
    (𝓝 (∫ ω, g (Ylim ω) ∂Q)) at ht
  simpa only [hn, he] using ht

theorem weak_map_ae_continuous {E F : Type*}
    [PseudoMetricSpace E] [TopologicalSpace.SeparableSpace E] [MeasurableSpace E] [BorelSpace E]
    [TopologicalSpace F] [MeasurableSpace F] [BorelSpace F]
    {μ : ℕ → Measure E} {ν : Measure E}
    [∀ n, IsProbabilityMeasure (μ n)] [IsProbabilityMeasure ν]
    (hw : S03.WeakLimit μ ν) {φ : E → F} (hφ : Measurable φ)
    (hc : ∀ᵐ x ∂ν, ContinuousAt φ x) :
    S03.WeakLimit (fun n => (μ n).map φ) (ν.map φ) := by
  refine ⟨fun _ => inferInstance, inferInstance, fun f => ?_⟩
  have ht := weak_bounded_varying hw
    (fun _ => f.continuous.measurable.comp hφ) (f.continuous.measurable.comp hφ)
    ‖f‖ (fun _ _ => f.norm_coe_le_norm _) ?_
  · simpa only [Function.comp_apply,
      integral_map hφ.aemeasurable f.continuous.aestronglyMeasurable] using ht
  · filter_upwards [hc] with x hx
    intro y hy
    exact f.continuous.continuousAt.tendsto.comp (hx.tendsto.comp hy)

#print axioms weak_bounded_varying
#print axioms weak_map_ae_continuous
end CriticalFK.P163
