import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-! Dominated convergence for rays whose rescaled upper endpoint tends to
infinity. The functions only need to be measurable on the actual ray. -/

noncomputable section

open Filter Set MeasureTheory
open scoped Topology

namespace CriticalFK.F02

theorem norm_intervalIntegral_le_integral_Ioi {f : ℝ → ℂ} {bound : ℝ → ℝ} {b : ℝ}
    (hb : 1 ≤ b) (hint : IntegrableOn bound (Ioi 1)) (hpos : ∀ t ∈ Ioi 1, 0 ≤ bound t)
    (hbound : ∀ t ∈ Ioc 1 b, ‖f t‖ ≤ bound t) :
    ‖∫ t in (1 : ℝ)..b, f t‖ ≤ ∫ t in Ioi (1 : ℝ), bound t := by
  classical
  have h := MeasureTheory.norm_integral_le_of_norm_le
    ((integrable_indicator_iff measurableSet_Ioi).mpr hint)
    (f := (Ioc 1 b).indicator f) (by
      apply Filter.Eventually.of_forall
      intro t
      by_cases ht : t ∈ Ioc 1 b
      · simpa only [indicator_of_mem ht,
          indicator_of_mem (show t ∈ Ioi (1 : ℝ) from ht.1)] using hbound t ht
      · rw [indicator_of_notMem ht, norm_zero]
        by_cases ht' : t ∈ Ioi 1
        · simpa only [indicator_of_mem ht'] using hpos t ht'
        · simp only [indicator_of_notMem ht', le_refl])
  simpa only [integral_indicator measurableSet_Ioc, integral_indicator measurableSet_Ioi,
    intervalIntegral.integral_of_le hb] using h

theorem tendsto_intervalIntegral_atTop_of_dominated
    {F : ℕ → ℝ → ℂ} {g : ℝ → ℂ} {bound : ℝ → ℝ} {b : ℕ → ℝ}
    (hb : Tendsto b atTop atTop)
    (hmeas : ∀ᶠ n in atTop, AEStronglyMeasurable (F n) (volume.restrict (Ioc 1 (b n))))
    (hint : IntegrableOn bound (Ioi 1)) (hpos : ∀ t ∈ Ioi 1, 0 ≤ bound t)
    (hbound : ∀ᶠ n in atTop, ∀ t ∈ Ioc 1 (b n), ‖F n t‖ ≤ bound t)
    (hlim : ∀ t ∈ Ioi 1, Tendsto (fun n => F n t) atTop (𝓝 (g t))) :
    Tendsto (fun n => ∫ t in (1 : ℝ)..b n, F n t) atTop (𝓝 (∫ t in Ioi (1 : ℝ), g t)) := by
  classical
  let G (n : ℕ) : ℝ → ℂ := (Ioc 1 (b n)).indicator (F n)
  let B : ℝ → ℝ := (Ioi 1).indicator bound
  have hm : ∀ᶠ n in atTop, AEStronglyMeasurable (G n) volume := by
    filter_upwards [hmeas] with n hn
    exact (aestronglyMeasurable_indicator_iff measurableSet_Ioc).mpr hn
  have hB : Integrable B volume := (integrable_indicator_iff measurableSet_Ioi).mpr hint
  have hG : ∀ᶠ n in atTop, ∀ᵐ t ∂volume, ‖G n t‖ ≤ B t := by
    filter_upwards [hbound] with n hn
    apply Filter.Eventually.of_forall
    intro t
    by_cases ht : t ∈ Ioc 1 (b n)
    · simpa only [G, B, indicator_of_mem ht,
        indicator_of_mem (show t ∈ Ioi (1 : ℝ) from ht.1)] using hn t ht
    · simp only [G, indicator_of_notMem ht, norm_zero]
      by_cases ht' : t ∈ Ioi 1
      · simpa only [B, indicator_of_mem ht'] using hpos t ht'
      · simp only [B, indicator_of_notMem ht', le_refl]
  have hlimG : ∀ᵐ t ∂volume, Tendsto (fun n => G n t) atTop (𝓝 ((Ioi 1).indicator g t)) := by
    apply Filter.Eventually.of_forall
    intro t
    by_cases ht : t ∈ Ioi 1
    · rw [indicator_of_mem ht]
      apply (hlim t ht).congr'
      filter_upwards [hb.eventually (eventually_ge_atTop t)] with n hn
      exact (indicator_of_mem (show t ∈ Ioc 1 (b n) from ⟨ht, hn⟩) (F n)).symm
    · rw [indicator_of_notMem ht]
      apply tendsto_const_nhds.congr'
      filter_upwards [] with n
      exact (indicator_of_notMem (show t ∉ Ioc 1 (b n) from fun hh => ht hh.1) (F n)).symm
  have ht := tendsto_integral_filter_of_dominated_convergence B hm hG hB hlimG
  simp only [G, integral_indicator measurableSet_Ioc, integral_indicator measurableSet_Ioi] at ht
  apply ht.congr'
  filter_upwards [hb.eventually (eventually_ge_atTop 1)] with n hn
  exact (intervalIntegral.integral_of_le hn).symm

theorem integrable_hankel_envelope (α β : ℝ) {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun t : ℝ => t ^ (|α| + |β|) * Real.exp (-c * t / 2)) (Ioi 1) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow
    (s := |α| + |β|) (p := 1) (b := c / 2)
    (by linarith [abs_nonneg α, abs_nonneg β]) (by norm_num) (by positivity)
  have he : (fun t : ℝ => t ^ (|α| + |β|) * Real.exp (-c * t / 2)) =
      (fun t : ℝ => t ^ (|α| + |β|) * Real.exp (-(c / 2) * t ^ (1 : ℝ))) := by
    funext t
    rw [Real.rpow_one]
    congr 2 <;> ring
  rw [he]
  exact h.mono_set (show Ioi (1 : ℝ) ⊆ Ioi 0 from fun t ht =>
    lt_trans (by norm_num : (0 : ℝ) < 1) ht)

end CriticalFK.F02
