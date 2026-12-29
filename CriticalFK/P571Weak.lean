import CriticalFK.P571Step
import CriticalFK.S09DefsComparison
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Integral.Layercake

/-! P571: lower semicontinuity of the dyadic advances and the portmanteau inequality for them. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal
namespace CriticalFK.P571
open CriticalFK.S15 CriticalFK.P30

theorem lsc_indicator {E : Type*} [TopologicalSpace E] {O : Set E} (hO : IsOpen O) {f : E → ℝ≥0∞}
    (hf : Continuous f) : LowerSemicontinuous (O.indicator f) := by
  intro x y hy
  by_cases hx : x ∈ O
  · rw [indicator_of_mem hx] at hy
    filter_upwards [hO.mem_nhds hx, (hf.tendsto x).eventually (lt_mem_nhds hy)] with z hz h
    rwa [indicator_of_mem hz]
  · rw [indicator_of_notMem hx] at hy; exact absurd hy not_lt_zero

theorem lsc_step (m : ℕ) {V : Set ℂ} (hV : IsOpen V) : LowerSemicontinuous (step m V) := by
  classical
  refine lowerSemicontinuous_sum fun l _ => lsc_indicator
    (ContinuousMap.isOpen_setOfPred_mapsTo (isCompact_ccell m l) hV) ?_
  exact (ContinuousEvalConst.continuous_eval_const _).edist
    (ContinuousEvalConst.continuous_eval_const _)

theorem step_lt_top (m : ℕ) (V : Set ℂ) (β : Curve ℂ) : step m V β < ∞ := by
  classical
  refine ENNReal.sum_lt_top.2 fun l _ => ?_
  by_cases h : β ∈ {β : Curve ℂ | MapsTo β (ccell m l) V}
  · rw [indicator_of_mem h]; exact edist_lt_top _ _
  · rw [indicator_of_notMem h]; exact ENNReal.zero_lt_top

/-- Weak limits in the sense of S09 are weak limits of probability measures. -/
theorem weak_prob {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {μ : ℕ → Measure E} {ν : Measure E} (hp : ∀ n, IsProbabilityMeasure (μ n))
    (h : S09.FiniteWeakly μ ν) : ∃ hν : IsProbabilityMeasure ν,
      Tendsto (β := ProbabilityMeasure E) (fun n => ⟨μ n, hp n⟩) atTop
        (𝓝 (⟨ν, hν⟩ : ProbabilityMeasure E)) := by
  have := h.2.1
  have h1 := h.2.2 (fun _ => 1) continuous_const (by
    refine Bornology.IsBounded.subset (Bornology.isBounded_singleton (x := (1 : ℝ))) ?_
    rintro _ ⟨x, rfl⟩; rfl)
  simp only [integral_const, smul_eq_mul, mul_one] at h1
  have h2 : ∀ n, (μ n).real univ = 1 := fun n => by have := hp n; exact probReal_univ
  simp only [h2] at h1
  have h3 : ν.real univ = 1 := (tendsto_nhds_unique h1 tendsto_const_nhds)
  have hν : IsProbabilityMeasure ν := ⟨by
    rw [← ENNReal.ofReal_toReal (measure_ne_top ν univ)]
    change ENNReal.ofReal (ν.real univ) = 1
    rw [h3, ENNReal.ofReal_one]⟩
  refine ⟨hν, ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.2 fun f => ?_⟩
  exact h.2.2 f f.continuous f.isBounded_range

/-- Fatou's lemma for weak limits and lower semicontinuous functions with finite values. -/
theorem lintegral_lsc_le_liminf {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]
    [HasOuterApproxClosed E]
    {μ : ℕ → Measure E} {ν : Measure E} (hp : ∀ n, IsProbabilityMeasure (μ n))
    (h : S09.FiniteWeakly μ ν) {F : E → ℝ≥0∞} (hF : LowerSemicontinuous F) (hF' : ∀ x, F x < ∞) :
    ∫⁻ x, F x ∂ν ≤ liminf (fun n => ∫⁻ x, F x ∂μ n) atTop := by
  obtain ⟨hν, ht⟩ := weak_prob hp h
  have cake : ∀ ρ : Measure E, ∫⁻ x, F x ∂ρ =
      ∫⁻ t in Ioi (0 : ℝ), ρ {x | ENNReal.ofReal t < F x} := by
    intro ρ
    have h1 := lintegral_eq_lintegral_meas_lt ρ (f := fun x => (F x).toReal)
      (Eventually.of_forall fun x => ENNReal.toReal_nonneg) hF.measurable.ennreal_toReal.aemeasurable
    simp only [ENNReal.ofReal_toReal (hF' _).ne] at h1
    rw [h1]
    refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    congr 1; ext x
    exact (ENNReal.ofReal_lt_iff_lt_toReal (le_of_lt ht) (hF' x).ne).symm
  simp only [cake]
  have hm : ∀ ρ : Measure E, Measurable fun t : ℝ => ρ {x | ENNReal.ofReal t < F x} := fun ρ =>
    Antitone.measurable fun s t hst => measure_mono fun x hx =>
      lt_of_le_of_lt (ENNReal.ofReal_le_ofReal hst) hx
  refine (lintegral_mono fun t => ?_).trans (lintegral_liminf_le fun n => hm (μ n))
  exact ProbabilityMeasure.le_liminf_measure_open_of_tendsto ht (hF.isOpen_preimage _)

end CriticalFK.P571

#print axioms CriticalFK.P571.lintegral_lsc_le_liminf
