import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! P30: the density `(1 - w² c)^(-1/2) (1 - w² c̄)^(-1/2)` of the conformal map of the disc onto a
rectangle. Its real part is positive in the open disc; its size is at most `C (1-|w|)^(-1/2)`. -/

noncomputable section
open Set Filter Topology Complex
open scoped ComplexConjugate
namespace CriticalFK.P30

/-- The branch of `z^(-1/2)` on the right half-plane. -/
def isq (z : ℂ) : ℂ := z ^ (-(1 / 2) : ℂ)

theorem isq_sq {z : ℂ} (hz : z ≠ 0) : isq z ^ 2 = z⁻¹ := by
  rw [isq, ← cpow_mul_nat, ← cpow_neg_one]
  congr 1
  push_cast
  ring

theorem isq_conj {z : ℂ} (hz : 0 < z.re) : isq (conj z) = conj (isq z) := by
  have harg : z.arg ≠ Real.pi := by
    have := (abs_arg_lt_pi_div_two_iff.2 (Or.inl hz))
    have h2 := (abs_lt.1 this).2
    intro h; rw [h] at h2; linarith [Real.pi_pos]
  have h2 : conj (-(1 / 2) : ℂ) = -(1 / 2) := by
    rw [show (-(1 / 2) : ℂ) = ((-(1 / 2) : ℝ) : ℂ) by push_cast; ring, conj_ofReal]
  rw [isq, isq, conj_cpow _ _ harg, h2]

theorem norm_isq {z : ℂ} : ‖isq z‖ = ‖z‖ ^ (-(1 / 2) : ℝ) := by
  have : (-(1 / 2) : ℂ) = ((-(1 / 2) : ℝ) : ℂ) := by push_cast; ring
  rw [isq, this, norm_cpow_real]

theorem abs_im_lt_isq {z : ℂ} (hz : 0 < z.re) : |(isq z).im| < (isq z).re := by
  have hz0 : z ≠ 0 := by rintro rfl; simp at hz
  have h := abs_arg_lt_pi_div_two_iff.2 (Or.inl hz)
  have hr : 0 < ‖z‖ ^ (-(1 / 2) : ℝ) := Real.rpow_pos_of_pos (norm_pos_iff.2 hz0) _
  have e : isq z = ((‖z‖ ^ (-(1 / 2) : ℝ) : ℝ) : ℂ) * exp (((-(z.arg / 2) : ℝ) : ℂ) * I) := by
    rw [isq, cpow_def_of_ne_zero hz0]
    have h1 : log z = ((Real.log ‖z‖ : ℝ) : ℂ) + (z.arg : ℂ) * I := by
      rw [log]
    rw [h1, Real.rpow_def_of_pos (norm_pos_iff.2 hz0), ofReal_exp, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hb := abs_lt.1 h
  have hcos : 0 < Real.cos (z.arg / 2) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  rw [e, re_ofReal_mul, im_ofReal_mul, exp_ofReal_mul_I_re, exp_ofReal_mul_I_im, Real.cos_neg,
    Real.sin_neg, abs_mul, abs_of_pos hr, abs_neg]
  refine mul_lt_mul_of_pos_left ?_ hr
  rw [abs_lt]
  have hs : 0 < Real.cos (z.arg) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have h2 : Real.cos z.arg = Real.cos (z.arg / 2) ^ 2 - Real.sin (z.arg / 2) ^ 2 := by
    have := Real.cos_two_mul (z.arg / 2)
    have h3 := Real.sin_sq_add_cos_sq (z.arg / 2)
    rw [show 2 * (z.arg / 2) = z.arg by ring] at this
    linarith
  constructor <;> nlinarith

theorem continuousAt_isq {z : ℂ} (hz : 0 < z.re) : ContinuousAt isq z :=
  continuousAt_cpow_const (Or.inl hz)

theorem differentiableAt_isq {z : ℂ} (hz : 0 < z.re) : DifferentiableAt ℂ isq z :=
  (differentiableAt_id).cpow_const (Or.inl hz)

/-- The density, for `c` on the unit circle. -/
def den (c w : ℂ) : ℂ := isq (1 - w ^ 2 * c) * isq (1 - w ^ 2 * conj c)

theorem re_pos_of_norm_le {c w : ℂ} (hc : ‖c‖ = 1) (hw : ‖w‖ ≤ 1) (h : w ^ 2 * c ≠ 1) :
    0 < (1 - w ^ 2 * c).re := by
  have h1 : ‖w ^ 2 * c‖ ≤ 1 := by
    rw [norm_mul, hc, mul_one, norm_pow]; exact pow_le_one₀ (norm_nonneg _) hw
  have h2 := re_le_norm (w ^ 2 * c)
  rw [sub_re, one_re, sub_pos]
  refine lt_of_le_of_ne (h2.trans h1) fun e => h ?_
  have h3 : ‖w ^ 2 * c‖ = 1 := le_antisymm h1 (e ▸ h2)
  have h4 : (w ^ 2 * c).im = 0 := by
    have h5 := Complex.sq_norm (w ^ 2 * c)
    rw [normSq_apply, h3, e] at h5
    nlinarith
  exact Complex.ext e h4

theorem ne_one_of_norm_lt {c w : ℂ} (hc : ‖c‖ = 1) (hw : ‖w‖ < 1) : w ^ 2 * c ≠ 1 := by
  intro h
  have h1 : ‖w ^ 2 * c‖ < 1 := by
    rw [norm_mul, hc, mul_one, norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hw two_ne_zero
  rw [h, norm_one] at h1; exact lt_irrefl _ h1

theorem den_re_pos {c w : ℂ} (hc : ‖c‖ = 1) (hw : ‖w‖ ≤ 1) (h : w ^ 2 * c ≠ 1)
    (h' : w ^ 2 * conj c ≠ 1) : 0 < (den c w).re := by
  have h1 := abs_lt.1 (abs_im_lt_isq (re_pos_of_norm_le hc hw h))
  have h2 := abs_lt.1 (abs_im_lt_isq (re_pos_of_norm_le (by simpa using hc) hw h'))
  rw [den, mul_re]
  nlinarith [h1.1, h1.2, h2.1, h2.2]

theorem continuousAt_den {c w : ℂ} (hc : ‖c‖ = 1) (hw : ‖w‖ ≤ 1) (h : w ^ 2 * c ≠ 1)
    (h' : w ^ 2 * conj c ≠ 1) : ContinuousAt (fun p : ℂ × ℂ => den p.1 p.2) (c, w) := by
  have h1 : ContinuousAt (fun p : ℂ × ℂ => 1 - p.2 ^ 2 * p.1) (c, w) := by fun_prop
  have h2 : ContinuousAt (fun p : ℂ × ℂ => 1 - p.2 ^ 2 * conj p.1) (c, w) :=
    (continuous_const.sub ((continuous_snd.pow 2).mul (continuous_conj.comp
      continuous_fst))).continuousAt
  have h3 : ContinuousAt (fun p : ℂ × ℂ => isq (1 - p.2 ^ 2 * p.1)) (c, w) :=
    ContinuousAt.comp (f := fun p : ℂ × ℂ => 1 - p.2 ^ 2 * p.1) (g := isq)
      (continuousAt_isq (re_pos_of_norm_le hc hw h)) h1
  have h4 : ContinuousAt (fun p : ℂ × ℂ => isq (1 - p.2 ^ 2 * conj p.1)) (c, w) :=
    ContinuousAt.comp (f := fun p : ℂ × ℂ => 1 - p.2 ^ 2 * conj p.1) (g := isq)
      (continuousAt_isq (re_pos_of_norm_le (by simpa using hc) hw h')) h2
  exact h3.mul h4

theorem continuousAt_den' {c w : ℂ} (hc : ‖c‖ = 1) (hw : ‖w‖ ≤ 1) (h : w ^ 2 * c ≠ 1)
    (h' : w ^ 2 * conj c ≠ 1) : ContinuousAt (den c) w :=
  ContinuousAt.comp (f := fun w => (c, w)) (g := fun p : ℂ × ℂ => den p.1 p.2)
    (continuousAt_den hc hw h h') (by fun_prop)

theorem differentiableOn_den {c : ℂ} (hc : ‖c‖ = 1) :
    DifferentiableOn ℂ (den c) (Metric.ball 0 1) := by
  intro w hw
  have hw' : ‖w‖ < 1 := by simpa using hw
  have hc' : ‖conj c‖ = 1 := by simpa using hc
  refine DifferentiableAt.differentiableWithinAt ?_
  refine DifferentiableAt.mul ?_ ?_
  · exact DifferentiableAt.comp w (f := fun w => 1 - w ^ 2 * c) (differentiableAt_isq
      (re_pos_of_norm_le hc hw'.le (ne_one_of_norm_lt hc hw'))) (by fun_prop)
  · exact DifferentiableAt.comp w (f := fun w => 1 - w ^ 2 * conj c) (differentiableAt_isq
      (re_pos_of_norm_le hc' hw'.le (ne_one_of_norm_lt hc' hw'))) (by fun_prop)

/-- At most one of the two factors is small. -/
theorem den_bound {c w : ℂ} (hc : ‖c‖ = 1) {t : ℝ} (ht : t < 1) (hw : ‖w‖ ≤ t) {m : ℝ}
    (hm : 0 < m) (hm' : m ≤ ‖c - conj c‖ / 2) : ‖den c w‖ ≤ (m * (1 - t)) ^ (-(1 / 2) : ℝ) := by
  have h0 : 0 ≤ t := (norm_nonneg _).trans hw
  have hc' : ‖conj c‖ = 1 := by simpa using hc
  have low : ∀ d : ℂ, ‖d‖ = 1 → 1 - t ≤ ‖1 - w ^ 2 * d‖ := fun d hd => by
    have h1 : ‖w ^ 2 * d‖ ≤ t := by
      rw [norm_mul, hd, mul_one, norm_pow]; nlinarith [norm_nonneg w]
    have h2 := norm_sub_norm_le (1 : ℂ) (w ^ 2 * d)
    rw [norm_one] at h2; linarith
  have hsum : ‖c - conj c‖ ≤ ‖1 - w ^ 2 * c‖ + ‖1 - w ^ 2 * conj c‖ := by
    have hcc : c * conj c = 1 := by rw [mul_conj, normSq_eq_norm_sq, hc]; simp
    have e : c - conj c = c * (1 - w ^ 2 * conj c) - conj c * (1 - w ^ 2 * c) := by
      linear_combination 0 * hcc
    rw [e]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul, hc, hc', one_mul, one_mul, add_comm]
  have hprod : m * (1 - t) ≤ ‖1 - w ^ 2 * c‖ * ‖1 - w ^ 2 * conj c‖ := by
    have l1 := low c hc
    have l2 := low _ hc'
    have ht' : 0 < 1 - t := by linarith
    rcases le_total ‖1 - w ^ 2 * c‖ ‖1 - w ^ 2 * conj c‖ with h | h
    · have : m ≤ ‖1 - w ^ 2 * conj c‖ := by linarith
      nlinarith
    · have : m ≤ ‖1 - w ^ 2 * c‖ := by linarith
      nlinarith
  rw [den, norm_mul, norm_isq, norm_isq, ← Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
  exact Real.rpow_le_rpow_of_nonpos (mul_pos hm (by linarith)) hprod (by norm_num)

theorem den_neg (c w : ℂ) : den c (-w) = den c w := by simp [den]

theorem den_conj {c w : ℂ} (hc : ‖c‖ = 1) (hw : ‖w‖ < 1) : den c (conj w) = conj (den c w) := by
  have hc' : ‖conj c‖ = 1 := by simpa using hc
  have h1 := isq_conj (re_pos_of_norm_le hc hw.le (ne_one_of_norm_lt hc hw))
  have h2 := isq_conj (re_pos_of_norm_le hc' hw.le (ne_one_of_norm_lt hc' hw))
  simp only [map_sub, map_one, map_mul, map_pow, conj_conj] at h1 h2
  rw [den, den, map_mul, ← h1, ← h2, mul_comm]

theorem den_sq {c w : ℂ} (h : w ^ 2 * c ≠ 1) (h' : w ^ 2 * conj c ≠ 1) :
    den c w ^ 2 = ((1 - w ^ 2 * c) * (1 - w ^ 2 * conj c))⁻¹ := by
  rw [den, mul_pow, isq_sq (sub_ne_zero.2 h.symm), isq_sq (sub_ne_zero.2 h'.symm), mul_inv]

end CriticalFK.P30
