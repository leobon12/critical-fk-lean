import CriticalFK.P90InverseGamma
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! P99: inverse-Gamma laws `b²/E_r` as `r` tends to one. One value of the Laplace transform of `1/v` gives the
scale `b`; no subsequences are needed for the constants. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace CriticalFK.P99

theorem integral_gamma {r : ℝ} (hr : 0 < r) (g : ℝ → ℝ) :
    ∫ e, g e ∂gammaMeasure r 1 =
      (Real.Gamma r)⁻¹ * ∫ e in Ioi (0 : ℝ), e ^ (r - 1) * Real.exp (-e) * g e := by
  have hG := Real.Gamma_pos_of_pos hr
  have h1 : ∫ e, g e ∂gammaMeasure r 1 = ∫ e, (gammaPDF r 1 e).toReal • g e :=
    integral_withDensity_eq_integral_toReal_smul (measurable_gammaPDFReal r 1).ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top) g
  have h2 : ∀ e, (gammaPDF r 1 e).toReal • g e =
      (Ici (0 : ℝ)).indicator (fun e => (Real.Gamma r)⁻¹ * (e ^ (r - 1) * Real.exp (-e) * g e)) e := fun e => by
    by_cases he : 0 ≤ e
    · rw [indicator_of_mem (show e ∈ Ici (0 : ℝ) from he), gammaPDF_of_nonneg he, ENNReal.toReal_ofReal (by positivity),
        Real.one_rpow, one_mul, smul_eq_mul]
      ring
    · rw [indicator_of_notMem (show e ∉ Ici (0 : ℝ) from he), gammaPDF_of_neg (not_le.1 he)]
      simp
  rw [h1, integral_congr_ae (ae_of_all _ h2), integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi,
    integral_const_mul]

theorem laplace_gamma {r b : ℝ} (hr : 0 < r) (hb : 0 < b) :
    ∫ e, expNegInvGlue (b ^ 2 / e) ∂gammaMeasure r 1 = (1 / (1 + (b ^ 2)⁻¹)) ^ r := by
  have hG := Real.Gamma_pos_of_pos hr
  have hk : 0 < 1 + (b ^ 2)⁻¹ := by positivity
  rw [integral_gamma hr]
  have h : ∫ e in Ioi (0 : ℝ), e ^ (r - 1) * Real.exp (-e) * expNegInvGlue (b ^ 2 / e) =
      ∫ e in Ioi (0 : ℝ), e ^ (r - 1) * Real.exp (-((1 + (b ^ 2)⁻¹) * e)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun e he => ?_
    have he : 0 < e := he
    have h3 : expNegInvGlue (b ^ 2 / e) = Real.exp (-(b ^ 2 / e)⁻¹) := by
      rw [expNegInvGlue, ite_eq_right (not_le.2 (by positivity))]
    simp only [h3, mul_assoc, ← Real.exp_add]
    congr 2
    rw [inv_div]; ring
  rw [h, Real.integral_rpow_mul_exp_neg_mul_Ioi hr hk]
  field_simp

theorem expNegInvGlue_le_one (x : ℝ) : expNegInvGlue x ≤ 1 := by
  unfold expNegInvGlue
  split_ifs with h
  · exact zero_le_one
  · exact Real.exp_le_one_iff.2 (neg_nonpos.2 (inv_nonneg.2 (not_le.1 h).le))

theorem expNegInvGlue_lt_one (x : ℝ) : expNegInvGlue x < 1 := by
  unfold expNegInvGlue
  split_ifs with h
  · exact zero_lt_one
  · rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 (neg_neg_iff_pos.2 (inv_pos.2 (not_le.1 h)))

theorem continuous_glue : Continuous expNegInvGlue := (expNegInvGlue.contDiff (n := 0)).continuous

/-- One value of the Laplace transform fixes the limit of the scale. -/
theorem scale_limit {T : Type} {l : Filter T} {r b : T → ℝ} (hr : ∀ᶠ t in l, 0 < r t) (hr1 : Tendsto r l (𝓝 1))
    (hb : ∀ᶠ t in l, 0 < b t) {φ : ℝ} (h0 : 0 < φ) (h1 : φ < 1)
    (H : Tendsto (fun t => (1 / (1 + (b t ^ 2)⁻¹)) ^ r t) l (𝓝 φ)) :
    0 < √(φ / (1 - φ)) ∧ Tendsto b l (𝓝 (√(φ / (1 - φ)))) := by
  have hφ : 0 < 1 - φ := sub_pos.2 h1
  refine ⟨Real.sqrt_pos.2 (div_pos h0 hφ), ?_⟩
  have h2 : Tendsto (fun t => ((1 / (1 + (b t ^ 2)⁻¹)) ^ r t) ^ (r t)⁻¹) l (𝓝 φ) := by
    have := H.rpow (hr1.inv₀ one_ne_zero) (Or.inl h0.ne')
    simpa using this
  have h3 := (h2.div (tendsto_const_nhds (x := (1 : ℝ)).sub h2) hφ.ne').sqrt
  refine h3.congr' ?_
  filter_upwards [hr, hb] with t ht hbt
  have hk : 0 < 1 + (b t ^ 2)⁻¹ := by positivity
  have e : ((1 / (1 + (b t ^ 2)⁻¹)) ^ r t) ^ (r t)⁻¹ = 1 / (1 + (b t ^ 2)⁻¹) := by
    rw [← Real.rpow_mul (by positivity), mul_inv_cancel₀ ht.ne', Real.rpow_one]
  simp only [Pi.div_apply, e]
  rw [show 1 / (1 + (b t ^ 2)⁻¹) / (1 - 1 / (1 + (b t ^ 2)⁻¹)) = b t ^ 2 by field_simp; ring, Real.sqrt_sq hbt.le]

theorem tendsto_gamma {r b : ℕ → ℝ} (hr : ∀ n, r n ∈ Icc (1 : ℝ) 2) (hr1 : Tendsto r atTop (𝓝 1))
    {b₀ : ℝ} (hb : Tendsto b atTop (𝓝 b₀)) {g : ℝ → ℝ} (hg : Continuous g) {C : ℝ} (hC : ∀ x, |g x| ≤ C) :
    Tendsto (fun n => ∫ e, g (b n ^ 2 / e) ∂gammaMeasure (r n) 1) atTop
      (𝓝 (∫ e, g (b₀ ^ 2 / e) ∂gammaMeasure 1 1)) := by
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  rw [integral_gamma one_pos]
  simp only [fun n => integral_gamma (zero_lt_one.trans_le (hr n).1) (fun e => g (b n ^ 2 / e))]
  have hΓ : Tendsto (fun n => (Real.Gamma (r n))⁻¹) atTop (𝓝 (Real.Gamma 1)⁻¹) := by
    refine Tendsto.inv₀ (((Real.differentiableAt_Gamma fun m => ?_).continuousAt.tendsto).comp hr1) (by simp)
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith
  refine hΓ.mul ?_
  have hi : IntegrableOn (fun e : ℝ => C * (Real.exp (-e) + e * Real.exp (-e))) (Ioi 0) := by
    refine Integrable.const_mul (Integrable.add ?_ ?_) C
    · have := Real.GammaIntegral_convergent (s := 1) one_pos
      have h : IntegrableOn (fun x : ℝ => Real.exp (-x)) (Ioi 0) := by simpa using this
      exact h
    · have := Real.GammaIntegral_convergent (s := 2) two_pos
      refine this.congr_fun (fun e he => ?_) measurableSet_Ioi
      show Real.exp (-e) * e ^ ((2 : ℝ) - 1) = _
      norm_num [mul_comm]
  refine tendsto_integral_of_dominated_convergence _ (fun n => ?_) hi (fun n => ?_) ?_
  · have h1 : Measurable fun e : ℝ => e ^ (r n - 1) * Real.exp (-e) * g (b n ^ 2 / e) :=
      ((measurable_id.pow_const _).mul (by fun_prop)).mul (hg.measurable.comp (measurable_const.div measurable_id))
    exact h1.aestronglyMeasurable
  · refine (ae_restrict_mem measurableSet_Ioi).mono fun e he => ?_
    have he : 0 < e := he
    have h1 : e ^ (r n - 1) ≤ 1 + e := by
      rcases le_total e 1 with h | h
      · exact (Real.rpow_le_one he.le h (by linarith [(hr n).1])).trans (by linarith)
      · refine (Real.rpow_le_rpow_of_exponent_le h (show r n - 1 ≤ 1 by linarith [(hr n).2])).trans ?_
        rw [Real.rpow_one]; linarith
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ e ^ (r n - 1) * Real.exp (-e))]
    calc _ ≤ ((1 + e) * Real.exp (-e)) * C :=
          mul_le_mul (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le) (hC _) (abs_nonneg _) (by positivity)
      _ = _ := by ring
  · refine (ae_restrict_mem measurableSet_Ioi).mono fun e he => ?_
    have he : 0 < e := he
    refine Tendsto.mul (Tendsto.mul_const _ ?_) ((hg.tendsto _).comp ((hb.pow 2).div_const e))
    exact tendsto_const_nhds.rpow (hr1.sub_const 1) (Or.inl he.ne')

end CriticalFK.P99
