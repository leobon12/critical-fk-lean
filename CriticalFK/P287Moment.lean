import CriticalFK.P287Integral
import MoT.POIA

/-! P287, 9: moments of a positive random variable `X` with `E e^{-lX} = exp(-C l^b)`, uniformly in `1/2 ≤ b ≤ 9/16`, `c₀ ≤ C ≤ C₀`. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology MoT
open scoped ENNReal NNReal

namespace CriticalFK.P287

theorem lint_u' {φ : ℝ} (hφ : 0 < φ) :
    ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal u * ENNReal.ofReal (Real.exp (-(φ * u))) = ENNReal.ofReal ((φ ^ 2)⁻¹) := by
  have h1 := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 2) (by norm_num) hφ
  have h2 : ∫ u in Ioi (0 : ℝ), u * Real.exp (-(φ * u)) = (φ ^ 2)⁻¹ := by
    rw [show (φ ^ 2)⁻¹ = (1 / φ) ^ (2 : ℝ) * Real.Gamma 2 by
      rw [Real.Gamma_two, mul_one, Real.rpow_two, one_div, inv_pow], ← h1]
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
    norm_num
  have hi : IntegrableOn (fun u : ℝ => u * Real.exp (-(φ * u))) (Ioi 0) := by
    by_contra h
    rw [integral_undef h] at h2
    exact absurd h2.symm (by positivity)
  rw [← h2, ofReal_integral_eq_lintegral_ofReal hi ((ae_restrict_mem measurableSet_Ioi).mono fun u hu =>
    mul_nonneg (le_of_lt hu) (Real.exp_pos _).le)]
  exact setLIntegral_congr_fun measurableSet_Ioi fun u hu => (ENNReal.ofReal_mul (le_of_lt hu)).symm

/-- `x^{-2} ≤ ∫ l e^{-lx} dl`, with `x = 0, ∞` allowed. -/
theorem neg_two_le (x : ℝ≥0∞) : x ^ (-2 : ℝ) ≤ ∫⁻ l in Ioi (0 : ℝ), ENNReal.ofReal l * POIA.nexp (ENNReal.ofReal l * x) := by
  have key : ∀ φ : ℝ, 0 < φ → x ≤ ENNReal.ofReal φ →
      ENNReal.ofReal ((φ ^ 2)⁻¹) ≤ ∫⁻ l in Ioi (0 : ℝ), ENNReal.ofReal l * POIA.nexp (ENNReal.ofReal l * x) := by
    intro φ hφ hx
    rw [← lint_u' hφ]
    refine setLIntegral_mono' measurableSet_Ioi fun l hl => mul_le_mul_right ?_ _
    have hl' : (0 : ℝ) < l := hl
    rw [← POIA.nexp_ofReal (by positivity), mul_comm φ, ENNReal.ofReal_mul hl'.le]
    exact POIA.nexp_antitone (mul_le_mul_right hx _)
  by_cases h0 : x = 0
  · refine le_of_le_of_eq le_top (Eq.symm (ENNReal.eq_top_of_forall_nnreal_le fun r => ?_))
    refine le_trans ?_ (key (1 / (1 + r)) (by positivity) (by rw [h0]; exact zero_le))
    rw [← ENNReal.ofReal_coe_nnreal]
    refine ENNReal.ofReal_le_ofReal ?_
    have hr : (0 : ℝ) ≤ r := r.2
    rw [one_div, inv_pow, inv_inv]; nlinarith
  by_cases ht : x = ⊤
  · rw [ht, ENNReal.top_rpow_of_neg (by norm_num)]; exact zero_le
  · have hx := ENNReal.toReal_pos h0 ht
    have h := key _ hx (ENNReal.ofReal_toReal ht).ge
    refine le_trans (le_of_eq ?_) h
    conv_lhs => rw [← ENNReal.ofReal_toReal ht]
    rw [ENNReal.ofReal_rpow_of_pos hx, Real.rpow_neg hx.le, Real.rpow_two]

/-- `κ x^{1/4} ≤ ∫ (1 - e^{-lx}) l^{-5/4} dl`, `κ = 4 Γ(3/4)`. -/
theorem quarter_le (x : ℝ≥0∞) : ENNReal.ofReal (Real.Gamma (1 - 1 / 4) / (1 / 4)) * x ^ (1 / 4 : ℝ) ≤
    ∫⁻ l in Ioi (0 : ℝ), (1 - POIA.nexp (ENNReal.ofReal l * x)) * ENNReal.ofReal (l ^ (-1 - 1 / 4 : ℝ)) := by
  have hκ : 0 < Real.Gamma (1 - 1 / 4) / (1 / 4) := div_pos (Real.Gamma_pos_of_pos (by norm_num)) (by norm_num)
  have key : ∀ φ : ℝ, 0 < φ → ENNReal.ofReal φ ≤ x → ENNReal.ofReal (φ ^ (1 / 4 : ℝ) * (Real.Gamma (1 - 1 / 4) / (1 / 4))) ≤
      ∫⁻ l in Ioi (0 : ℝ), (1 - POIA.nexp (ENNReal.ofReal l * x)) * ENNReal.ofReal (l ^ (-1 - 1 / 4 : ℝ)) := by
    intro φ hφ hx
    rw [← lint_levy (by norm_num) (by norm_num) hφ]
    refine setLIntegral_mono' measurableSet_Ioi fun l hl => mul_le_mul_left ?_ _
    have hl' : (0 : ℝ) < l := hl
    rw [ENNReal.ofReal_sub _ (Real.exp_pos _).le, ENNReal.ofReal_one, ← POIA.nexp_ofReal (by positivity), mul_comm φ, ENNReal.ofReal_mul hl'.le]
    exact tsub_le_tsub_left (POIA.nexp_antitone (mul_le_mul_right hx _)) _
  by_cases h0 : x = 0
  · rw [h0, ENNReal.zero_rpow_of_pos (by norm_num), mul_zero]; exact zero_le
  by_cases ht : x = ⊤
  · refine le_of_le_of_eq le_top (Eq.symm (ENNReal.eq_top_of_forall_nnreal_le fun r => ?_))
    set κ := Real.Gamma (1 - 1 / 4) / (1 / 4) with hk
    have hr : (0 : ℝ) ≤ r := r.2
    refine le_trans ?_ (key (((r + 1) / κ) ^ (4 : ℝ)) (by positivity) (by rw [ht]; exact le_top))
    rw [← ENNReal.ofReal_coe_nnreal]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← Real.rpow_mul (by positivity)]
    norm_num
    rw [div_mul_cancel₀ _ hκ.ne']; linarith
  · have hx := ENNReal.toReal_pos h0 ht
    refine le_trans (le_of_eq ?_) (key _ hx (ENNReal.ofReal_toReal ht).le)
    conv_lhs => rw [← ENNReal.ofReal_toReal ht]
    rw [ENNReal.ofReal_rpow_of_pos hx, ← ENNReal.ofReal_mul hκ.le, mul_comm]

theorem one_sub_nexp_le {y : ℝ} (hy : 0 ≤ y) : 1 - POIA.nexp (ENNReal.ofReal y) ≤ ENNReal.ofReal y := by
  rw [POIA.nexp_ofReal hy, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (Real.exp_pos _).le]
  exact ENNReal.ofReal_le_ofReal (by linarith [Real.add_one_le_exp (-y)])

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [SFinite P] {X : Ω → ℝ≥0∞} {b C c₀ C₀ : ℝ}

/-- **Negative moment.** -/
theorem moment_neg (hX : Measurable X) (hc : 0 < c₀) (h1 : 1 / 2 ≤ b) (hC : c₀ ≤ C)
    (h : ∀ l : ℝ, 0 < l → ∫⁻ ω, POIA.nexp (ENNReal.ofReal l * X ω) ∂P = POIA.nexp (ENNReal.ofReal (C * l ^ b))) :
    ∫⁻ ω, X ω ^ (-2 : ℝ) ∂P ≤ ENNReal.ofReal (1 + 720 / c₀ ^ 6) := by
  have hm : Measurable fun q : Ω × ℝ => ENNReal.ofReal q.2 * POIA.nexp (ENNReal.ofReal q.2 * X q.1) :=
    (ENNReal.measurable_ofReal.comp measurable_snd).mul (POIA.continuous_nexp.measurable.comp
      ((ENNReal.measurable_ofReal.comp measurable_snd).mul (hX.comp measurable_fst)))
  calc ∫⁻ ω, X ω ^ (-2 : ℝ) ∂P ≤ ∫⁻ ω, (∫⁻ l in Ioi (0 : ℝ), ENNReal.ofReal l * POIA.nexp (ENNReal.ofReal l * X ω)) ∂P := lintegral_mono fun ω => neg_two_le _
    _ = ∫⁻ l in Ioi (0 : ℝ), ∫⁻ ω, ENNReal.ofReal l * POIA.nexp (ENNReal.ofReal l * X ω) ∂P := lintegral_lintegral_swap hm.aemeasurable
    _ ≤ ∫⁻ l in Ioi (0 : ℝ), ((Ioc (0 : ℝ) 1).indicator (fun l => ENNReal.ofReal (l ^ ((1 : ℝ) - 1))) l +
          (Ioi (1 : ℝ)).indicator (fun l => ENNReal.ofReal (720 / c₀ ^ 6) * ENNReal.ofReal (l ^ (-1 - 1 : ℝ))) l) := by
        refine setLIntegral_mono' measurableSet_Ioi fun l hl => ?_
        have hl' : (0 : ℝ) < l := hl
        have hpow : 0 < l ^ b := Real.rpow_pos_of_pos hl' b
        have hC' : 0 < C := hc.trans_le hC
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, h l hl', POIA.nexp_ofReal (by positivity), ← ENNReal.ofReal_mul hl'.le]
        rcases le_or_gt l 1 with h3 | h3
        · rw [indicator_of_mem (show l ∈ Ioc (0 : ℝ) 1 from ⟨hl', h3⟩)]
          refine le_trans (ENNReal.ofReal_le_ofReal ?_) le_self_add
          rw [sub_self, Real.rpow_zero]
          have : Real.exp (-(C * l ^ b)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith [mul_pos hC' hpow])
          nlinarith [Real.exp_pos (-(C * l ^ b))]
        · rw [indicator_of_mem (show l ∈ Ioi (1 : ℝ) from h3)]
          refine le_trans ?_ le_add_self
          rw [← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          set y := c₀ * l ^ (1 / 2 : ℝ) with hy
          have hy0 : 0 < y := by positivity
          have h4 : y ≤ C * l ^ b := mul_le_mul hC (Real.rpow_le_rpow_of_exponent_le h3.le h1) (by positivity) hC'.le
          have h5 : y ^ 6 / 720 ≤ Real.exp y := by
            have := Real.pow_div_factorial_le_exp y hy0.le 6
            norm_num [Nat.factorial] at this; exact this
          have h6 : y ^ 6 = c₀ ^ 6 * l ^ 3 := by
            rw [hy, mul_pow]; congr 1
            rw [← Real.rpow_natCast, ← Real.rpow_mul hl'.le, ← Real.rpow_natCast]; norm_num
          have h7 : Real.exp (-(C * l ^ b)) ≤ 720 / (c₀ ^ 6 * l ^ 3) := by
            refine (Real.exp_le_exp.2 (neg_le_neg h4)).trans ?_
            rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by positivity), inv_div, ← h6]; exact h5
          refine (mul_le_mul_of_nonneg_left h7 hl'.le).trans (le_of_eq ?_)
          rw [show (-1 - 1 : ℝ) = -2 by norm_num, Real.rpow_neg hl'.le, Real.rpow_two]
          field_simp
    _ = ENNReal.ofReal 1 + ENNReal.ofReal (720 / c₀ ^ 6) := by
        rw [lintegral_add_left (Measurable.indicator (by fun_prop) measurableSet_Ioc), lintegral_indicator measurableSet_Ioc,
          lintegral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioi,
          inter_eq_left.2 (show Ioc (0 : ℝ) 1 ⊆ Ioi 0 from fun z hz => hz.1),
          inter_eq_left.2 (show Ioi (1 : ℝ) ⊆ Ioi 0 from fun z hz => mem_Ioi.2 (one_pos.trans (mem_Ioi.1 hz))),
          lint_head one_pos zero_le_one, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lint_tail one_pos one_pos]
        simp
    _ = _ := by rw [← ENNReal.ofReal_add zero_le_one (by positivity)]

/-- **Positive moment.** -/
theorem moment_pos [IsProbabilityMeasure P] (hX : Measurable X) (h1 : 1 / 2 ≤ b) (hC0 : 0 ≤ C) (hC : C ≤ C₀)
    (h : ∀ l : ℝ, 0 < l → ∫⁻ ω, POIA.nexp (ENNReal.ofReal l * X ω) ∂P = POIA.nexp (ENNReal.ofReal (C * l ^ b))) :
    ∫⁻ ω, X ω ^ (1 / 4 : ℝ) ∂P ≤ ENNReal.ofReal ((C₀ * 4 + 4) / (Real.Gamma (1 - 1 / 4) / (1 / 4))) := by
  have hκ : 0 < Real.Gamma (1 - 1 / 4) / (1 / 4) := div_pos (Real.Gamma_pos_of_pos (by norm_num)) (by norm_num)
  have hC0' : 0 ≤ C₀ := hC0.trans hC
  have hn : Measurable fun q : Ω × ℝ => POIA.nexp (ENNReal.ofReal q.2 * X q.1) :=
    POIA.continuous_nexp.measurable.comp ((ENNReal.measurable_ofReal.comp measurable_snd).mul (hX.comp measurable_fst))
  have hp : Measurable fun q : Ω × ℝ => ENNReal.ofReal (q.2 ^ (-1 - 1 / 4 : ℝ)) :=
    ENNReal.measurable_ofReal.comp ((measurable_id.pow_const _).comp measurable_snd)
  rw [ENNReal.ofReal_div_of_pos hκ, ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.2 hκ).ne') (Or.inl ENNReal.ofReal_ne_top), mul_comm]
  calc _ = ∫⁻ ω, ENNReal.ofReal (Real.Gamma (1 - 1 / 4) / (1 / 4)) * X ω ^ (1 / 4 : ℝ) ∂P := (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
    _ ≤ ∫⁻ ω, (∫⁻ l in Ioi (0 : ℝ), (1 - POIA.nexp (ENNReal.ofReal l * X ω)) * ENNReal.ofReal (l ^ (-1 - 1 / 4 : ℝ))) ∂P := lintegral_mono fun ω => quarter_le _
    _ = ∫⁻ l in Ioi (0 : ℝ), ∫⁻ ω, (1 - POIA.nexp (ENNReal.ofReal l * X ω)) * ENNReal.ofReal (l ^ (-1 - 1 / 4 : ℝ)) ∂P :=
        lintegral_lintegral_swap ((measurable_const.sub hn).mul hp).aemeasurable
    _ ≤ ∫⁻ l in Ioi (0 : ℝ), ((Ioc (0 : ℝ) 1).indicator (fun l => ENNReal.ofReal C₀ * ENNReal.ofReal (l ^ ((1 / 4 : ℝ) - 1))) l +
          (Ioi (1 : ℝ)).indicator (fun l => ENNReal.ofReal (l ^ (-1 - 1 / 4 : ℝ))) l) := by
        refine setLIntegral_mono' measurableSet_Ioi fun l hl => ?_
        have hl' : (0 : ℝ) < l := hl
        have hnl : Measurable fun ω => POIA.nexp (ENNReal.ofReal l * X ω) := hn.comp (measurable_id.prodMk measurable_const)
        have e : ∫⁻ ω, (1 - POIA.nexp (ENNReal.ofReal l * X ω)) ∂P = 1 - POIA.nexp (ENNReal.ofReal (C * l ^ b)) := by
          rw [lintegral_sub hnl (by rw [h l hl']; exact POIA.nexp_ne_top _) (.of_forall fun ω => POIA.nexp_le_one _), h l hl']
          simp
        rw [lintegral_mul_const _ (f := fun ω => 1 - POIA.nexp (ENNReal.ofReal l * X ω)) (measurable_const.sub hnl), e]
        rcases le_or_gt l 1 with h3 | h3
        · rw [indicator_of_mem (show l ∈ Ioc (0 : ℝ) 1 from ⟨hl', h3⟩)]
          refine le_trans ((mul_le_mul_left (one_sub_nexp_le (by positivity)) _).trans ?_) le_self_add
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hC0']
          refine ENNReal.ofReal_le_ofReal ?_
          have h4 : l ^ b ≤ l ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hl' h3 h1
          have h5 : l ^ ((1 / 4 : ℝ) - 1) = l ^ (1 / 2 : ℝ) * l ^ (-1 - 1 / 4 : ℝ) := by rw [← Real.rpow_add hl']; norm_num
          rw [h5, ← mul_assoc]
          gcongr
        · rw [indicator_of_mem (show l ∈ Ioi (1 : ℝ) from h3)]
          exact le_trans ((mul_le_mul_left tsub_le_self _).trans (one_mul _).le) le_add_self
    _ = ENNReal.ofReal C₀ * ENNReal.ofReal 4 + ENNReal.ofReal 4 := by
        rw [lintegral_add_left (Measurable.indicator (by fun_prop) measurableSet_Ioc), lintegral_indicator measurableSet_Ioc,
          lintegral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioi,
          inter_eq_left.2 (show Ioc (0 : ℝ) 1 ⊆ Ioi 0 from fun z hz => hz.1),
          inter_eq_left.2 (show Ioi (1 : ℝ) ⊆ Ioi 0 from fun z hz => mem_Ioi.2 (one_pos.trans (mem_Ioi.1 hz))),
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lint_head (by norm_num) zero_le_one, lint_tail (by norm_num) one_pos]
        norm_num
    _ = _ := by rw [← ENNReal.ofReal_mul hC0', ← ENNReal.ofReal_add (by positivity) (by norm_num)]

end CriticalFK.P287
