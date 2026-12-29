import CriticalFK.P163WeakTransfer
import Mathlib.Analysis.Normed.Ring.Lemmas

/-! Varying weighted observations whose support has a uniform density bound.
The observation can vanish continuously at the boundary, so no continuity-set
condition is needed here. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology Classical
namespace CriticalFK.P163

theorem weighted_observation_limit {E : Type*} [PseudoMetricSpace E]
    [TopologicalSpace.SeparableSpace E] [MeasurableSpace E] [BorelSpace E]
    {μ : ℕ → Measure E} {ν : Measure E}
    [∀ n, IsProbabilityMeasure (μ n)] [IsProbabilityMeasure ν]
    (hw : S03.WeakLimit μ ν) {d f : ℕ → E → ℝ} {e g : E → ℝ}
    (hd : ∀ n, Measurable (d n)) (hf : ∀ n, Measurable (f n))
    (he : Measurable e) (hg : Measurable g)
    (hd0 : ∀ n x, 0 ≤ d n x) {B C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ n x, ‖f n x‖ ≤ B)
    (hbound : ∀ᶠ n in atTop, ∀ x, f n x ≠ 0 → d n x ≤ C)
    (hconv : ∀ᵐ x ∂ν, ∀ y : ℕ → E, Tendsto y atTop (𝓝 x) →
      Tendsto (fun n => f n (y n)) atTop (𝓝 (g x)) ∧
      (g x ≠ 0 → Tendsto (fun n => d n (y n)) atTop (𝓝 (e x)))) :
    Tendsto (fun n => ∫ x, d n x * f n x ∂μ n) atTop
      (𝓝 (∫ x, e x * g x ∂ν)) := by
  let F : ℕ → E → ℝ := fun n x => min C (d n x) * f n x
  let G : E → ℝ := fun x => min C (e x) * g x
  have hmin : ∀ n x, ‖min C (d n x)‖ ≤ C := by
    intro n x
    rw [Real.norm_eq_abs, abs_of_nonneg (le_min hC (hd0 n x))]
    exact min_le_left _ _
  have ht := weak_bounded_varying hw
    (fun n => (measurable_const.min (hd n)).mul (hf n))
    ((measurable_const.min he).mul hg) (C * B)
    (fun n x => show ‖F n x‖ ≤ C * B from by
      change ‖min C (d n x) * f n x‖ ≤ C * B
      rw [norm_mul]
      exact mul_le_mul (hmin n x) (hb n x) (norm_nonneg _) hC)
    (show ∀ᵐ x ∂ν, ∀ y : ℕ → E, Tendsto y atTop (𝓝 x) →
      Tendsto (fun n => F n (y n)) atTop (𝓝 (G x)) from ?_)
  · have hn : ∀ᶠ n in atTop, (∫ x, F n x ∂μ n) = ∫ x, d n x * f n x ∂μ n := by
      filter_upwards [hbound] with n hn
      apply integral_congr_ae
      filter_upwards with x
      by_cases hx : f n x = 0
      · simp [F, hx]
      · simp [F, min_eq_right (hn x hx)]
    have heq : (∫ x, G x ∂ν) = ∫ x, e x * g x ∂ν := by
      apply integral_congr_ae
      filter_upwards [hconv] with x hx
      by_cases hx0 : g x = 0
      · simp [G, hx0]
      · obtain ⟨hfx, hdx⟩ := hx (fun _ => x) tendsto_const_nhds
        have hel : e x ≤ C := le_of_tendsto (hdx hx0) (by
          filter_upwards [hbound, hfx.eventually_ne hx0] with n hn hfn
          exact hn x hfn)
        simp [G, min_eq_right hel]
    change Tendsto (fun n => ∫ x, F n x ∂μ n) atTop (𝓝 (∫ x, G x ∂ν)) at ht
    rw [heq] at ht
    exact ht.congr' hn
  · filter_upwards [hconv] with x hx
    intro y hy
    obtain ⟨hfy, hdy⟩ := hx y hy
    by_cases hx0 : g x = 0
    · have hdB : IsBoundedUnder (· ≤ ·) atTop (norm ∘ fun n => min C (d n (y n))) :=
        ⟨C, show ∀ᶠ n : ℕ in atTop, ‖min C (d n (y n))‖ ≤ C from
          Eventually.of_forall fun n => hmin n (y n)⟩
      simpa only [F, G, hx0, mul_zero] using
        isBoundedUnder_le_mul_tendsto_zero hdB (by simpa only [hx0] using hfy)
    · exact (tendsto_const_nhds.min (hdy hx0)).mul hfy

#print axioms weighted_observation_limit
end CriticalFK.P163
