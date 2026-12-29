import CriticalFK.P619AreaLow
import CriticalFK.P619Area
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-! P619: decay in the height of the loop. The extremes of the radial part over the span of the loop, times any variable with a tenth moment. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P619
open S49 S08 S01

abbrev Smp := ShapeSample × ChainShape
/-- Field and shape of the loop, independent. -/
abbrev plaw : Measure Smp := palmShapeInput whole

section
attribute [local irreducible] osc
theorem measurable_osc_wide (κ t : ℝ) (K : ℕ) : Measurable fun x : Smp => osc κ t (wide K x.2) x.1 := by
  have h : Measurable fun p : ShapeSample × ℕ => osc κ t p.2 p.1 := measurable_from_prod_countable_left fun n => measurable_osc κ t n
  have h2 : Measurable fun x : Smp => (x.1, wide K x.2) := measurable_fst.prodMk ((measurable_wide K).comp measurable_snd)
  exact h.comp h2
end

/-- A bound of `exp (-κ R)` over the span and `K` more. -/
def dip (κ t : ℝ) (K : ℕ) (x : Smp) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-κ * radialDeficit 0 x.1 t)) * osc (10 * κ) t (wide K x.2) x.1 ^ (1 / 10 : ℝ)

theorem measurable_radial (t : ℝ) : Measurable fun ω : ShapeSample => radialDeficit 0 ω t :=
  P44.measurable_radialDeficit.comp (measurable_const.prodMk (measurable_id.prodMk measurable_const))

theorem measurable_dip (κ t : ℝ) (K : ℕ) : Measurable (dip κ t K) :=
  ((((measurable_radial t).comp measurable_fst).const_mul _).exp.ennreal_ofReal).mul ((measurable_osc_wide _ _ _).pow_const _)

theorem dip_spec {κ : ℝ} (hκ : 0 ≤ κ) (t : ℝ) (K : ℕ) {x : Smp} (hω : (∀ i, x.1.1 i 0 = 0) ∧ ∀ i, x.1.2.1 i 0 = 0) {s : ℝ}
    (hs : s ∈ Icc (t - wide K x.2) (t + wide K x.2)) : ENNReal.ofReal (Real.exp (-κ * radialDeficit 0 x.1 s)) ≤ dip κ t K x := by
  have h1 := osc_spec (a := 10 * κ) (by positivity) hω hs
  have h2 : ENNReal.ofReal (Real.exp (κ * |radialDeficit 0 x.1 s - radialDeficit 0 x.1 t|)) ≤ osc (10 * κ) t (wide K x.2) x.1 ^ (1 / 10 : ℝ) := by
    refine le_trans (le_of_eq ?_) (ENNReal.rpow_le_rpow h1 (by norm_num))
    rw [ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul]
    congr 2; ring
  refine le_trans ?_ (mul_le_mul_right h2 _)
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
  nlinarith [mul_le_mul_of_nonneg_left (neg_abs_le (radialDeficit 0 x.1 s - radialDeficit 0 x.1 t)) hκ]

/-- A small exponential moment of the span bounds the oscillation over the span. -/
theorem osc_wide (hC : E4_chain) : ∃ κ₀ > (0 : ℝ), ∀ K : ℕ, ∃ M : ℝ≥0∞, M < ⊤ ∧ ∀ κ : ℝ, 0 ≤ κ → κ ≤ κ₀ → ∀ t : ℝ,
    ∫⁻ x, osc (10 * κ) t (wide K x.2) x.1 ∂plaw ≤ M := by
  have := hC.1
  obtain ⟨-, -, -, hpos, b, hb, hfin⟩ := hC
  refine ⟨Real.sqrt (b / 28800), by positivity, fun K => ⟨ENNReal.ofReal (72 * Real.exp (b * (1 + K))) * ∫⁻ a, ENNReal.ofReal (Real.exp (b * a.2.1)) ∂chainShapeLaw whole,
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin, fun κ hκ hκ' t => ?_⟩⟩
  have h2 : 288 * (10 * κ) ^ 2 ≤ b := by
    have h3 : κ ^ 2 ≤ b / 28800 := by
      calc κ ^ 2 ≤ Real.sqrt (b / 28800) ^ 2 := by gcongr
        _ = b / 28800 := Real.sq_sqrt (by positivity)
    nlinarith
  rw [plaw, palmShapeInput, lintegral_prod_symm _ (measurable_osc_wide _ _ _).aemeasurable, ← lintegral_const_mul _ (by fun_prop)]
  refine lintegral_mono_ae ?_
  filter_upwards [hpos] with a ha
  refine (lintegral_osc_le (10 * κ) t (wide K a)).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity), mul_assoc (72 : ℝ), ← Real.exp_add]
  refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by norm_num))
  have h4 : (wide K a : ℝ) ≤ a.2.1 + 1 + K := by
    unfold wide; push_cast; linarith [(Nat.ceil_lt_add_one ha.1).le]
  calc 288 * (10 * κ) ^ 2 * (wide K a : ℝ) ≤ b * (a.2.1 + 1 + K) := mul_le_mul h2 h4 (Nat.cast_nonneg _) hb.le
    _ = _ := by ring

/-- **Decay**, uniform in `κ² |t|`. -/
theorem decay (hC : E4_chain) : ∃ κ₀ > (0 : ℝ), ∀ K : ℕ, ∃ M : ℝ≥0∞, M < ⊤ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ → ∀ (t : ℝ) (Z : Smp → ℝ≥0∞),
    AEMeasurable Z plaw → ∫⁻ x, dip κ t K x * Z x ∂plaw ≤
      ENNReal.ofReal (216 * (1 + κ ^ 2 * |t|) ^ (-(6 / 5) : ℝ)) * (M + ∫⁻ x, Z x ^ (10 : ℝ) ∂plaw) ^ (1 / 5 : ℝ) := by
  have := hC.1
  obtain ⟨κ₀, h0, H⟩ := osc_wide hC
  refine ⟨κ₀, h0, fun K => ?_⟩
  obtain ⟨M, hM, h⟩ := H K
  refine ⟨M, hM, fun κ hκ hκ' t Z hZ => ?_⟩
  have mE : Measurable fun x : Smp => ENNReal.ofReal (Real.exp (-κ * radialDeficit 0 x.1 t)) := (((measurable_radial t).comp measurable_fst).const_mul _).exp.ennreal_ofReal
  have mO := (measurable_osc_wide (10 * κ) t K).pow_const (1 / 10 : ℝ)
  have hpq : Real.HolderConjugate (5 / 4) 5 := by rw [Real.holderConjugate_iff]; norm_num
  have h1 := ENNReal.lintegral_mul_le_Lp_mul_Lq plaw hpq mE.aemeasurable (mO.aemeasurable.mul hZ)
  refine le_trans (le_of_eq ?_) (h1.trans (mul_le_mul' ?_ ?_))
  · refine lintegral_congr fun x => ?_
    simp only [dip, Pi.mul_apply, mul_assoc]
  · have h2 : ∫⁻ x, ENNReal.ofReal (Real.exp (-κ * radialDeficit 0 x.1 t)) ^ (5 / 4 : ℝ) ∂plaw ≤
        ENNReal.ofReal (216 * (1 + κ ^ 2 * |t|) ^ (-(3 / 2) : ℝ)) := by
      have e1 : ∀ ω : ShapeSample, ENNReal.ofReal (Real.exp (-κ * radialDeficit 0 ω t)) ^ (5 / 4 : ℝ) ≤ ENNReal.ofReal (Real.exp (-κ * radialDeficit 0 ω t)) := fun ω => by
        have h5 : ENNReal.ofReal (Real.exp (-κ * radialDeficit 0 ω t)) ≤ 1 := by
          have h6 : 0 ≤ radialDeficit 0 ω t := by unfold radialDeficit; split_ifs <;> exact MoT.condPos_nonneg _ _ _ _
          exact ENNReal.ofReal_le_one.2 (Real.exp_le_one_iff.2 (by nlinarith [mul_nonneg hκ.le h6]))
        calc _ ≤ ENNReal.ofReal (Real.exp (-κ * radialDeficit 0 ω t)) ^ (1 : ℝ) := ENNReal.rpow_le_rpow_of_exponent_ge h5 (by norm_num)
          _ = _ := ENNReal.rpow_one _
      have mE' : Measurable fun ω : ShapeSample => ENNReal.ofReal (Real.exp (-κ * radialDeficit 0 ω t)) := ((measurable_radial t).const_mul _).exp.ennreal_ofReal
      calc _ ≤ ∫⁻ x : Smp, ENNReal.ofReal (Real.exp (-κ * radialDeficit 0 x.1 t)) ∂plaw := lintegral_mono fun x => e1 x.1
        _ = ∫⁻ ω, ENNReal.ofReal (Real.exp (-κ * radialDeficit 0 ω t)) ∂shapeLaw := by
            rw [plaw, palmShapeInput]
            exact (measurePreserving_fst (μ := shapeLaw) (ν := chainShapeLaw whole)).lintegral_comp mE'
        _ ≤ _ := radial_decay hκ t
    refine (ENNReal.rpow_le_rpow h2 (by norm_num)).trans ?_
    have hp : 0 < 1 + κ ^ 2 * |t| := by positivity
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hp.le]
    refine ENNReal.ofReal_le_ofReal ?_
    have e2 : (-(3 / 2) : ℝ) * (1 / (5 / 4)) = -(6 / 5) := by norm_num
    rw [e2]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    calc (216 : ℝ) ^ (1 / (5 / 4) : ℝ) ≤ 216 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 216 := Real.rpow_one _
  · refine ENNReal.rpow_le_rpow ?_ (by norm_num)
    have mO' : Measurable fun x : Smp => osc (10 * κ) t (wide K x.2) x.1 := measurable_osc_wide _ _ _
    calc _ ≤ ∫⁻ x : Smp, osc (10 * κ) t (wide K x.2) x.1 + Z x ^ (10 : ℝ) ∂plaw := by
          refine lintegral_mono fun x => ?_
          refine (mul_rpow_split _ _ (by norm_num)).trans (le_of_eq ?_)
          rw [← ENNReal.rpow_mul]; norm_num
      _ = _ := lintegral_add_left mO' _
      _ ≤ _ := by gcongr; exact h κ hκ.le hκ' t

end CriticalFK.P619
