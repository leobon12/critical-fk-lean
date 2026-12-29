import CriticalFK.P456Recon
import CriticalFK.S42Statements
import CriticalCase.Prob.Reversible

/-! # P456. The Laplace transform of the lengths of the pieces solves (E*) -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology MoT.Lev
open scoped ENNReal NNReal Classical

namespace CriticalFK.P456
open S42 (IsCauchySide)
open P143 (shift back shift_val leftNeBot)

variable {μ : Measure SP}

/-- `e^{-αa - βT}`. -/
def ex2 (α β : ℝ) (p : ℝ × ℝ) : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-(α * p.1 + β * p.2)))
lemma meas_ex2 (α β : ℝ) : Measurable (ex2 α β) := by unfold ex2; fun_prop

def LT (μ : Measure SP) (α β : ℝ) : ℝ≥0∞ := ∫⁻ e, ex2 α β e.1 ∂BB μ

lemma lint_exp {b : ℝ} (hb : 0 < b) : ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-(b * x))) = ENNReal.ofReal (1 / b) := by
  have h1 := integrableOn_exp_mul_Ioi (neg_neg_of_pos hb) 0
  have h2 := integral_exp_mul_Ioi (neg_neg_of_pos hb) 0
  simp only [neg_mul] at h1 h2
  rw [← ofReal_integral_eq_lintegral_ofReal h1 (.of_forall fun x => (Real.exp_pos _).le), h2]
  congr 1; simp

lemma LT_sq (hμ : IsCauchySide μ) {β : ℝ} (hβ : 0 < β) : LT μ 0 β * LT μ 0 β = ENNReal.ofReal (1 / β) := by
  have := hμ.prob
  have m1 : Measurable fun e : E => ex2 0 β e.1 := (meas_ex2 0 β).comp measurable_fst
  have h := split2 (F := fun e e' => ex2 0 β e.1 * ex2 0 β e'.1) ((m1.comp measurable_fst).mul (m1.comp measurable_snd)) hμ
  have h1 : ∫⁻ e, ∫⁻ e', ex2 0 β e.1 * ex2 0 β e'.1 ∂BB μ ∂BB μ = LT μ 0 β * LT μ 0 β := by
    rw [LT, ← lintegral_mul_const _ m1]
    exact lintegral_congr fun e => lintegral_const_mul _ m1
  rw [← h1, ← h, ← lint_exp hβ]
  have h2 : ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-(β * x))) = ∫⁻ s, ENNReal.ofReal (Real.exp (-(β * (s : ℝ≥0)))) ∂leb := by
    rw [lint_leb (by fun_prop)]
    exact setLIntegral_congr_fun measurableSet_Ioi fun x hx => by simp only [Real.coe_toNNReal x (le_of_lt hx)]
  rw [h2]
  refine lintegral_congr_ae ?_
  filter_upwards [leb_pos] with s hs
  refine (lintegral_congr_ae (g := fun _ => ENNReal.ofReal (Real.exp (-(β * s)))) ?_).trans (by simp)
  filter_upwards [ae_fix hμ hs] with w a1
  obtain ⟨g, hg⟩ := a1.at hs
  have e4 : (pre s w).1.2 = g := by rw [hg.pre_eq]
  have e5 : (pre s (back s w)).1.2 = s - g := by rw [hg.back_at.pre_eq]; exact NNReal.coe_sub hg.lt.le
  simp only [ex2, e4, e5]
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  congr 2; ring

lemma LT_zero_pos (hμ : IsCauchySide μ) {β : ℝ} (hβ : 0 < β) : LT μ 0 β ≠ 0 ∧ LT μ 0 β ≠ ⊤ := by
  have h := LT_sq hμ hβ
  constructor
  · intro h0
    rw [h0, zero_mul] at h
    exact (ENNReal.ofReal_pos.2 (by positivity : 0 < 1 / β)).ne h
  · intro h0
    rw [h0, ENNReal.top_mul_top] at h
    exact ENNReal.ofReal_ne_top h.symm

/-- The factor of one excursion. -/
def JJ (μ : Measure SP) (α β : ℝ) : ℝ≥0∞ := ∫⁻ y, ex2 0 β y.1 * (∫⁻ l in Ioi (0 : ℝ), jd l y.1.1 * ENNReal.ofReal (1 - Real.exp (-α * l))) ∂BB μ

lemma LT_eq (hμ : IsCauchySide μ) {α β : ℝ} (hα : 0 < α) :
    LT μ 0 β = LT μ α β + LT μ 0 β * (JJ μ α β * LT μ α β) := by
  have := sf_BB hμ
  have mα : Measurable fun e : E => ex2 α β e.1 := (meas_ex2 α β).comp measurable_fst
  have m0 : Measurable fun e : E => ex2 0 β e.1 := (meas_ex2 0 β).comp measurable_fst
  have ml : Measurable fun l : ℝ => ENNReal.ofReal (1 - Real.exp (-α * l)) := by fun_prop
  let H : E → ℝ × E → E → ℝ≥0∞ := fun e1 y e2 => ex2 0 β e1.1 * (ENNReal.ofReal (1 - Real.exp (-α * y.1)) * ex2 0 β y.2.1 * ex2 α β e2.1)
  have hH : Measurable fun p : E × (ℝ × E) × E => H p.1 p.2.1 p.2.2 :=
    (m0.comp measurable_fst).mul (((ml.comp (measurable_fst.comp (measurable_fst.comp measurable_snd))).mul
      (m0.comp (measurable_snd.comp (measurable_fst.comp measurable_snd)))).mul (mα.comp (measurable_snd.comp measurable_snd)))
  have hp := palm hH hμ
  have e1 : ∫⁻ e, sD H e ∂BB μ = ∫⁻ e, ex2 0 β e.1 * ENNReal.ofReal (1 - Real.exp (-α * e.1.1)) ∂BB μ := by
    refine lintegral_congr_ae ((ae_GE hμ).mono fun e he => ?_)
    dsimp only
    rw [sD, sum_en he.ad fun d => H (bef d e) (exc d e.2) (aft d e), ← he.telescope hα, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun d => ?_
    have h1 := he.end_eq d.2
    have h2 : (aft d e).1.2 = e.1.2 - d := rfl
    have h3 : (aft d e).1.1 = e.2.val d := rfl
    have h4 : (exc d e.2).1 = mn d e.2 - e.2.val d := rfl
    simp only [H, ex2, h2, h3, h4]
    rw [mul_comm (ENNReal.ofReal (1 - _)), mul_assoc, ← ENNReal.ofReal_mul (by
        have : Real.exp (-α * (mn d e.2 - e.2.val d)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [d.2.2])
        linarith), ← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
      ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    congr 1
    have h5 : (d : ℝ) = (bef d e).1.2 + (exc d e.2).2.1.2 := h1.symm
    rw [sub_mul, one_mul, ← Real.exp_add, mul_sub, mul_sub, ← Real.exp_add, ← Real.exp_add, mul_sub (Real.exp _), ← Real.exp_add, ← Real.exp_add]
    congr 2 <;> · rw [h5]; ring
  have e2 : ∫⁻ e1, ∫⁻ y, (∫⁻ l in Ioi (0 : ℝ), jd l y.1.1 * ∫⁻ e2, H e1 (l, y) e2 ∂BB μ) ∂BB μ ∂BB μ = LT μ 0 β * (JJ μ α β * LT μ α β) := by
    have a1 : ∀ e1 l y, ∫⁻ e2, H e1 (l, y) e2 ∂BB μ = ex2 0 β e1.1 * (ENNReal.ofReal (1 - Real.exp (-α * l)) * ex2 0 β y.1 * LT μ α β) := by
      intro e1 l y
      simp only [H]
      rw [lintegral_const_mul _ (mα.const_mul _), lintegral_const_mul _ mα]; rfl
    have a2 : ∀ e1 : E, ∀ y : E, ∫⁻ l in Ioi (0 : ℝ), jd l y.1.1 * ∫⁻ e2, H e1 (l, y) e2 ∂BB μ =
        ex2 0 β e1.1 * ((ex2 0 β y.1 * ∫⁻ l in Ioi (0 : ℝ), jd l y.1.1 * ENNReal.ofReal (1 - Real.exp (-α * l))) * LT μ α β) := by
      intro e1 y
      have mj : Measurable fun l : ℝ => jd l y.1.1 * ENNReal.ofReal (1 - Real.exp (-α * l)) := (meas_jd.comp (measurable_id.prodMk measurable_const)).mul ml
      rw [← lintegral_const_mul _ mj, ← lintegral_mul_const _ (mj.const_mul _), ← lintegral_const_mul _ ((mj.const_mul _).mul_const _)]
      refine lintegral_congr fun l => ?_
      rw [a1]; ring
    have mJ : Measurable fun y : E => ex2 0 β y.1 * ∫⁻ l in Ioi (0 : ℝ), jd l y.1.1 * ENNReal.ofReal (1 - Real.exp (-α * l)) := by
      refine m0.mul (Measurable.lintegral_prod_right' (f := fun p : E × ℝ => jd p.2 p.1.1.1 * ENNReal.ofReal (1 - Real.exp (-α * p.2))) ?_)
      exact (meas_jd.comp (measurable_snd.prodMk (by fun_prop))).mul (ml.comp measurable_snd)
    simp only [a2]
    have a3 : ∀ e1 : E, ∫⁻ y, ex2 0 β e1.1 * ((ex2 0 β y.1 * ∫⁻ l in Ioi (0 : ℝ), jd l y.1.1 * ENNReal.ofReal (1 - Real.exp (-α * l))) * LT μ α β) ∂BB μ =
        ex2 0 β e1.1 * (JJ μ α β * LT μ α β) := fun e1 => by
      rw [lintegral_const_mul _ (mJ.mul_const _), lintegral_mul_const _ mJ]; rfl
    simp only [a3]
    rw [lintegral_mul_const _ m0]; rfl
  rw [← e2, ← hp, e1, LT, LT, ← lintegral_add_left mα]
  refine lintegral_congr_ae ((ae_GE hμ).mono fun e he => ?_)
  simp only [ex2]
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_add (Real.exp_pos _).le (mul_nonneg (Real.exp_pos _).le (by
    have : Real.exp (-α * e.1.1) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [he.pa])
    linarith))]
  congr 1
  rw [mul_sub, mul_one, ← Real.exp_add]
  have : -(0 * e.1.1 + β * e.1.2) + -α * e.1.1 = -(α * e.1.1 + β * e.1.2) := by ring
  rw [this]; ring

/-! ## The kernel -/

lemma lint_x_exp {c : ℝ} (hc : 0 < c) : ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (x * Real.exp (-(c * x))) = ENNReal.ofReal (c ^ (-2 : ℝ)) := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 2) (by norm_num) hc
  have e : ∫ t in Ioi (0 : ℝ), t * Real.exp (-(c * t)) = c ^ (-2 : ℝ) := by
    have h2 : ∫ t in Ioi (0 : ℝ), t ^ ((2 : ℝ) - 1) * Real.exp (-(c * t)) = ∫ t in Ioi (0 : ℝ), t * Real.exp (-(c * t)) :=
      setIntegral_congr_fun measurableSet_Ioi fun t _ => by norm_num
    rw [← h2, h, Real.Gamma_two, mul_one, one_div, Real.inv_rpow hc.le, Real.rpow_neg hc.le]
  have hi : IntegrableOn (fun t : ℝ => t * Real.exp (-(c * t))) (Ioi 0) :=
    Integrable.of_integral_ne_zero (by rw [e]; exact (Real.rpow_pos_of_pos hc _).ne')
  rw [← ofReal_integral_eq_lintegral_ofReal hi ((ae_restrict_mem measurableSet_Ioi).mono fun t ht => mul_nonneg (le_of_lt ht) (Real.exp_pos _).le), e]

lemma lint_diff {x α : ℝ} (hx : 0 < x) (hα : 0 < α) :
    ∫⁻ l in Ioi (0 : ℝ), ENNReal.ofReal (x * Real.exp (-(x * l)) * (1 - Real.exp (-α * l))) = ENNReal.ofReal (α / (x + α)) := by
  have hxα : 0 < x + α := by linarith
  have i1 := integrableOn_exp_mul_Ioi (neg_neg_of_pos hx) 0
  have i2 := integrableOn_exp_mul_Ioi (neg_neg_of_pos hxα) 0
  have e : ∀ l : ℝ, x * Real.exp (-(x * l)) * (1 - Real.exp (-α * l)) = x * (Real.exp (-x * l) - Real.exp (-(x + α) * l)) := fun l => by
    rw [mul_sub, mul_sub, mul_one, mul_assoc x, ← Real.exp_add, neg_mul x l]; congr 3; ring
  simp only [e]
  have i3 : IntegrableOn (fun l => Real.exp (-x * l) - Real.exp (-(x + α) * l)) (Ioi 0) := i1.sub i2
  rw [← ofReal_integral_eq_lintegral_ofReal (i3.const_mul x) ((ae_restrict_mem measurableSet_Ioi).mono fun l hl => ?_)]
  · congr 1
    rw [integral_const_mul]
    rw [show ∫ l in Ioi (0 : ℝ), (Real.exp (-x * l) - Real.exp (-(x + α) * l)) = _ from integral_sub i1 i2, integral_exp_mul_Ioi (neg_neg_of_pos hx),
      integral_exp_mul_Ioi (neg_neg_of_pos hxα)]
    simp only [mul_zero, Real.exp_zero]
    field_simp; ring
  · have hl' : (0 : ℝ) < l := hl
    refine mul_nonneg hx.le (sub_nonneg.2 (Real.exp_le_exp.2 ?_))
    nlinarith

lemma kernel_eq {m α : ℝ} (hm : 0 < m) (hα : 0 < α) :
    ∫⁻ l in Ioi (0 : ℝ), jd l m * ENNReal.ofReal (1 - Real.exp (-α * l)) =
      ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (1 / Real.pi * (α / (x + α))) * ENNReal.ofReal (Real.exp (-(x * m))) := by
  have h1 : ∀ l ∈ Ioi (0 : ℝ), jd l m * ENNReal.ofReal (1 - Real.exp (-α * l)) =
      ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (1 / Real.pi) * ENNReal.ofReal (x * Real.exp (-((l + m) * x))) * ENNReal.ofReal (1 - Real.exp (-α * l)) := by
    intro l hl
    have hl' : (0 : ℝ) < l := hl
    rw [lintegral_mul_const _ (by fun_prop), lintegral_const_mul _ (by fun_prop), lint_x_exp (by linarith), jd, ENNReal.ofReal_mul (by positivity)]
  rw [setLIntegral_congr_fun measurableSet_Ioi h1, lintegral_lintegral_swap (by fun_prop)]
  refine setLIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
  have hx' : (0 : ℝ) < x := hx
  have h2 : ∀ l ∈ Ioi (0 : ℝ), ENNReal.ofReal (1 / Real.pi) * ENNReal.ofReal (x * Real.exp (-((l + m) * x))) * ENNReal.ofReal (1 - Real.exp (-α * l)) =
      ENNReal.ofReal (1 / Real.pi) * ENNReal.ofReal (Real.exp (-(x * m))) * ENNReal.ofReal (x * Real.exp (-(x * l)) * (1 - Real.exp (-α * l))) := by
    intro l hl
    have hl' : (0 : ℝ) < l := hl
    have h3 : 0 ≤ 1 - Real.exp (-α * l) := sub_nonneg.2 (Real.exp_le_one_iff.2 (by nlinarith))
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have : Real.exp (-((l + m) * x)) = Real.exp (-(x * m)) * Real.exp (-(x * l)) := by rw [← Real.exp_add]; congr 1; ring
    rw [this]; ring
  rw [setLIntegral_congr_fun measurableSet_Ioi h2, lintegral_const_mul _ (by fun_prop), lint_diff hx' hα, ENNReal.ofReal_mul (by positivity)]
  ring

lemma JJ_eq (hμ : IsCauchySide μ) {α β : ℝ} (hα : 0 < α) :
    JJ μ α β = ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (1 / Real.pi * (α / (x + α))) * LT μ x β := by
  have := sf_BB hμ
  have h1 : JJ μ α β = ∫⁻ y, (∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (1 / Real.pi * (α / (x + α))) * ex2 x β y.1) ∂BB μ := by
    refine lintegral_congr_ae ((ae_GE hμ).mono fun y hy => ?_)
    dsimp only
    rw [kernel_eq hy.pa hα, ← lintegral_const_mul _ (by fun_prop)]
    refine lintegral_congr fun x => ?_
    simp only [ex2]
    rw [mul_left_comm, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    congr 3; ring
  rw [h1, lintegral_lintegral_swap (by unfold ex2; fun_prop)]
  refine lintegral_congr fun x => ?_
  have m1 : Measurable fun e : E => ex2 x β e.1 := (meas_ex2 x β).comp measurable_fst
  exact lintegral_const_mul _ m1

end CriticalFK.P456
