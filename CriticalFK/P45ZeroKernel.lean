import CriticalFK.P45Survival
import Mathlib.MeasureTheory.Integral.DominatedConvergence

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P45
open S31 MoT.S04L1

lemma survival_zero_formula (h : S31.B2_KilledDensity) {t R : ℝ}
    (ht : 0 < t) (hR : 0 < R) :
    (brownLaw (brownAlive 0 0 t R)).toReal = ∫ x in (-R)..R, gKer 1 t x := by
  simpa using survival_formula h (δ := 0) (by norm_num) ht hR

lemma kernel_even (t x : ℝ) : gKer 1 t (-x) = gKer 1 t x := by
  simp [gKer]

lemma survival_zero_half (h : S31.B2_KilledDensity) {t R : ℝ}
    (ht : 0 < t) (hR : 0 < R) :
    (brownLaw (brownAlive 0 0 t R)).toReal = 2 * ∫ x in (0 : ℝ)..R, gKer 1 t x := by
  rw [survival_zero_formula h ht hR]
  have hc : Continuous (gKer 1 t) := by unfold gKer; fun_prop
  have hneg : (∫ x in (-R)..0, gKer 1 t x) = ∫ x in (0 : ℝ)..R, gKer 1 t x := by
    have h := intervalIntegral.integral_comp_neg (f := gKer 1 t) (a := 0) (b := R)
    simpa only [kernel_even, neg_zero] using h.symm
  have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hc.intervalIntegrable (-R) 0) (hc.intervalIntegrable 0 R)
  rw [hneg] at hadd
  linarith

lemma survival_zero_sub_le (h : S31.B2_KilledDensity) {t x y : ℝ}
    (ht : 0 < t) (hx : 0 < x) (hxy : x ≤ y) :
    (brownLaw (brownAlive 0 0 t y)).toReal -
      (brownLaw (brownAlive 0 0 t x)).toReal ≤
        2 * (y-x) / Real.sqrt (2 * Real.pi * t) := by
  rw [survival_zero_half h ht (hx.trans_le hxy), survival_zero_half h ht hx]
  have hc : Continuous (gKer 1 t) := by unfold gKer; fun_prop
  have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hc.intervalIntegrable 0 x) (hc.intervalIntegrable x y)
  have hb := kernel_interval_le ht.le hxy
  rw [mul_div_assoc]
  linarith

lemma scaled_kernel {t : ℝ} (ht : 0 < t) (x : ℝ) :
    Real.sqrt t * gKer 1 t x =
      (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x^2 / (2*t)) := by
  unfold gKer
  simp only [one_mul]
  rw [Real.sqrt_mul (by positivity : 0 ≤ 2 * Real.pi)]
  have hs : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
  field_simp

lemma survival_zero_tendsto (h : S31.B2_KilledDensity) {R : ℝ} (hR : 0 < R) :
    Tendsto (fun t => Real.sqrt t * (brownLaw (brownAlive 0 0 t R)).toReal)
      atTop (𝓝 (Real.sqrt (2 / Real.pi) * R)) := by
  let F : ℝ → ℝ → ℝ := fun t x =>
    (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x^2 / (2*t))
  have hm : ∀ t, AEStronglyMeasurable (F t) (volume.restrict (Ioc (-R) R)) := by
    intro t
    exact (by dsimp [F]; fun_prop : Continuous (F t)).aestronglyMeasurable
  have hb : ∀ᶠ t : ℝ in atTop, ∀ᵐ x ∂volume.restrict (Ioc (-R) R),
      ‖F t x‖ ≤ (Real.sqrt (2 * Real.pi))⁻¹ := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    exact ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (by dsimp [F]; positivity)]
      apply mul_le_of_le_one_right (by positivity)
      exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (sq_nonneg x)) (by positivity))
  have hl : ∀ᵐ x ∂volume.restrict (Ioc (-R) R),
      Tendsto (fun t => F t x) atTop (𝓝 ((Real.sqrt (2 * Real.pi))⁻¹)) := by
    refine ae_of_all _ fun x => ?_
    have hh : Tendsto (fun t : ℝ => -x^2 / (2*t)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_id.const_mul_atTop (by norm_num))
    simpa only [F, Function.comp_def, Real.exp_zero, mul_one] using
      (tendsto_const_nhds.mul (Real.continuous_exp.tendsto 0 |>.comp hh))
  have hlim := tendsto_integral_filter_of_dominated_convergence
    (fun _ : ℝ => (Real.sqrt (2 * Real.pi))⁻¹) (Eventually.of_forall hm) hb
    (integrable_const _) hl
  have hconst : (∫ _x in Ioc (-R) R, (Real.sqrt (2 * Real.pi))⁻¹) =
      Real.sqrt (2 / Real.pi) * R := by
    have hc := sqrt_survival_const (t := 1) (by norm_num) R
    simp only [Real.sqrt_one, mul_one, one_mul] at hc
    simpa [Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith : 0 ≤ R - -R),
      div_eq_mul_inv, sub_neg_eq_add, two_mul, mul_add, add_mul,
      max_eq_left (show 0 ≤ R + R by linarith)] using hc
  rw [hconst] at hlim
  apply hlim.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  rw [survival_zero_formula h ht hR, ← intervalIntegral.integral_const_mul,
    intervalIntegral.integral_of_le (by linarith : -R ≤ R)]
  exact setIntegral_congr_fun measurableSet_Ioc fun x _ => (scaled_kernel ht x).symm

end CriticalFK.P45
