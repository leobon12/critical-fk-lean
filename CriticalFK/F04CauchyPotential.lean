import CriticalFK.F04CauchySmallBall
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # Time-integrated Cauchy small-ball estimates. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace CriticalFK.F04.Potential

def potential (a r H : ℝ) : ℝ≥0∞ :=
  ∫⁻ t in Icc 0 H, (cauchyMeasure 0 (cauchyTimeScale t.toNNReal)) (Ioo (a - r) (a + r))

lemma inverse_integral {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (r : ℝ) :
    (∫ t in Icc δ 1, r / ((1 + (Real.pi / 2) ^ 2) * t)) =
      r / (1 + (Real.pi / 2) ^ 2) * Real.log (1 / δ) := by
  have he : (fun t : ℝ => r / ((1 + (Real.pi / 2) ^ 2) * t)) =
      fun t => (r / (1 + (Real.pi / 2) ^ 2)) * (1 / t) := by
    funext t
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  rw [he, integral_const_mul, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hδ1,
    integral_one_div_of_pos hδ (by norm_num)]

lemma centered_lower {δ r : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hr : 0 < r) (hrδ : r ≤ δ) :
    ENNReal.ofReal (r / (1 + (Real.pi / 2) ^ 2) * Real.log (1 / δ)) ≤
      potential 0 r 1 := by
  have hp : 0 < 1 + (Real.pi / 2) ^ 2 := by positivity
  have hi : IntegrableOn (fun t : ℝ => r / ((1 + (Real.pi / 2) ^ 2) * t)) (Icc δ 1) :=
    (continuousOn_const.div (continuousOn_const.mul continuousOn_id)
      (fun t ht => mul_ne_zero hp.ne' (ne_of_gt (hδ.trans_le ht.1)))).integrableOn_Icc
  have hn : ∀ᵐ t ∂volume.restrict (Icc δ 1), 0 ≤ r / ((1 + (Real.pi / 2) ^ 2) * t) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact div_nonneg hr.le (mul_nonneg hp.le (hδ.le.trans ht.1))
  calc
    _ = ∫⁻ t in Icc δ 1, ENNReal.ofReal (r / ((1 + (Real.pi / 2) ^ 2) * t)) := by
      rw [← ofReal_integral_eq_lintegral_ofReal hi hn, inverse_integral hδ hδ1]
    _ ≤ ∫⁻ t in Icc δ 1,
        (cauchyMeasure 0 (cauchyTimeScale t.toNNReal)) (Ioo (-r) r) := by
      apply setLIntegral_mono' measurableSet_Icc
      intro t ht
      have ht0 : 0 < t := hδ.trans_le ht.1
      have hh := SmallBall.centered_lower (Real.toNNReal_pos.mpr ht0) hr
        (show r ≤ (t.toNNReal : ℝ) by rw [Real.coe_toNNReal t ht0.le]; exact hrδ.trans ht.1)
      rwa [Real.coe_toNNReal t ht0.le] at hh
    _ ≤ potential 0 r 1 := by
      simp only [potential, zero_sub, zero_add]
      exact lintegral_mono_set fun t ht => ⟨hδ.le.trans ht.1, ht.2⟩

lemma away_upper {a r H : ℝ} (ha : a ≠ 0) (hr : 0 ≤ r)
    (hra : r ≤ |a| / 2) (hH : 0 ≤ H) :
    potential a r H ≤ ENNReal.ofReal (4 * r * H ^ 2 / a ^ 2) := by
  calc
    _ ≤ ∫⁻ _ in Icc (0 : ℝ) H, ENNReal.ofReal (4 * r * H / a ^ 2) := by
      apply setLIntegral_mono' measurableSet_Icc
      intro t ht
      apply (SmallBall.away_upper_alltime t.toNNReal ha hr hra).trans
      apply ENNReal.ofReal_le_ofReal
      rw [Real.coe_toNNReal t ht.1]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ht.2 (by positivity)) (sq_nonneg a)
    _ = _ := by
      rw [setLIntegral_const, Real.volume_Icc, sub_zero,
        ← ENNReal.ofReal_mul (by positivity : 0 ≤ 4 * r * H / a ^ 2)]
      congr 1
      ring

#print axioms centered_lower
#print axioms away_upper

end CriticalFK.F04.Potential
