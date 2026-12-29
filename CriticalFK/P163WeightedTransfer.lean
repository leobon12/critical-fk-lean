import CriticalFK.P163WeakTransfer
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! A bounded varying density on a continuity set preserves weak convergence.
Only an eventual bound is needed; the first finitely many laws retain their
exact densities. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology Classical
namespace CriticalFK.P163

lemma tendsto_indicator_off_frontier {E : Type*} [TopologicalSpace E]
    {A : Set E} {x : E} (hx : x ∉ frontier A) {y : ℕ → E}
    (hy : Tendsto y atTop (𝓝 x)) {f : ℕ → E → ℝ} {g : E → ℝ}
    (hf : x ∈ A → Tendsto (fun n => f n (y n)) atTop (𝓝 (g x))) :
    Tendsto (fun n => A.indicator (f n) (y n)) atTop (𝓝 (A.indicator g x)) := by
  by_cases ha : x ∈ A
  · have hi : A ∈ 𝓝 x := mem_interior_iff_mem_nhds.mp
      ((mem_interior_iff_notMem_frontier ha).mpr hx)
    rw [indicator_of_mem ha]
    apply (hf ha).congr'
    filter_upwards [hy.eventually hi] with n hn
    exact (indicator_of_mem hn _).symm
  · have hi : Aᶜ ∈ 𝓝 x := mem_interior_iff_mem_nhds.mp
      ((mem_interior_iff_notMem_frontier (show x ∈ Aᶜ from ha)).mpr
        (by simpa only [frontier_compl] using hx))
    rw [indicator_of_notMem ha]
    apply tendsto_const_nhds.congr'
    filter_upwards [hy.eventually hi] with n hn
    exact (indicator_of_notMem hn _).symm

theorem weighted_test_limit {E : Type*} [PseudoMetricSpace E]
    [TopologicalSpace.SeparableSpace E] [MeasurableSpace E] [BorelSpace E]
    {μ : ℕ → Measure E} {ν : Measure E}
    [∀ n, IsProbabilityMeasure (μ n)] [IsProbabilityMeasure ν]
    (hw : S03.WeakLimit μ ν) {A : Set E} (hA : MeasurableSet A)
    (hfront : ν (frontier A) = 0) {d : ℕ → E → ℝ≥0∞} {e : E → ℝ≥0∞}
    (hd : ∀ n, Measurable (d n)) (he : Measurable e)
    (hdt : ∀ n x, d n x < ⊤) (het : ∀ x, e x < ⊤)
    {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ᶠ n in atTop, ∀ x ∈ A, (d n x).toReal ≤ C)
    (hc : ∀ᵐ x ∂ν, x ∈ A → ∀ y : ℕ → E, Tendsto y atTop (𝓝 x) →
      Tendsto (fun n => (d n (y n)).toReal) atTop (𝓝 (e x).toReal))
    (F : BoundedContinuousFunction E ℝ) :
    Tendsto (fun n => ∫ x, F x ∂(μ n |>.restrict A |>.withDensity (d n))) atTop
      (𝓝 (∫ x, F x ∂(ν.restrict A).withDensity e)) := by
  let f : ℕ → E → ℝ := fun n => A.indicator (fun x => min C (d n x).toReal * F x)
  let g : E → ℝ := A.indicator (fun x => min C (e x).toReal * F x)
  have hbound : ∀ n x, ‖f n x‖ ≤ C * ‖F‖ := by
    intro n x
    by_cases hx : x ∈ A
    · dsimp [f]
      rw [indicator_of_mem hx, abs_mul, abs_of_nonneg
        (le_min hC ENNReal.toReal_nonneg)]
      exact mul_le_mul (min_le_left _ _) (F.norm_coe_le_norm x)
        (abs_nonneg _) hC
    · simp only [f, indicator_of_notMem hx, norm_zero]
      positivity
  have hlim := weak_bounded_varying hw
    (fun n => ((measurable_const.min (hd n).ennreal_toReal).mul F.continuous.measurable).indicator hA)
    (((measurable_const.min he.ennreal_toReal).mul F.continuous.measurable).indicator hA)
    (C * ‖F‖) hbound (show ∀ᵐ x ∂ν, ∀ y : ℕ → E, Tendsto y atTop (𝓝 x) →
      Tendsto (fun n => f n (y n)) atTop (𝓝 (g x)) from ?_)
  · have heq : ∀ᶠ n in atTop,
        (∫ x, f n x ∂μ n) = ∫ x, F x ∂(μ n |>.restrict A |>.withDensity (d n)) := by
      filter_upwards [hb] with n hn
      rw [integral_withDensity_eq_integral_toReal_smul (hd n)
        (Eventually.of_forall (hdt n)), ← integral_indicator hA]
      apply integral_congr_ae
      filter_upwards with x
      by_cases hx : x ∈ A
      · simp only [f, indicator_of_mem hx, min_eq_right (hn x hx), smul_eq_mul]
      · simp only [f, indicator_of_notMem hx]
    have heg : (∫ x, g x ∂ν) = ∫ x, F x ∂(ν.restrict A).withDensity e := by
      rw [integral_withDensity_eq_integral_toReal_smul he
        (Eventually.of_forall het), ← integral_indicator hA]
      apply integral_congr_ae
      filter_upwards [hc] with x hx
      by_cases ha : x ∈ A
      · have hle : (e x).toReal ≤ C := le_of_tendsto
          (hx ha (fun _ => x) tendsto_const_nhds) (hb.mono fun n hn => hn x ha)
        simp only [g, indicator_of_mem ha, min_eq_right hle, smul_eq_mul]
      · simp only [g, indicator_of_notMem ha]
    change Tendsto (fun n => ∫ x, f n x ∂μ n) atTop (𝓝 (∫ x, g x ∂ν)) at hlim
    rw [heg] at hlim
    exact hlim.congr' heq
  · filter_upwards [hc, measure_eq_zero_iff_ae_notMem.mp hfront] with x hx hf
    intro y hy
    apply tendsto_indicator_off_frontier hf hy
    intro ha
    exact (tendsto_const_nhds.min (hx ha y hy)).mul
      (F.continuous.continuousAt.tendsto.comp hy)

#print axioms weighted_test_limit
end CriticalFK.P163
