import CriticalFK.P98Tilt
import CriticalFK.P97Moment
import CriticalFK.P98FreeArea

/-! P283: from the area to the perimeter. Under the tilted law the ratio area / perimeter² has an inverse Gamma law, whose
negative moments are bounded; Hölder with the exponents 8 and 8/7 gives the moment of order 3/4 of the perimeter. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc
open scoped ENNReal NNReal
set_option autoImplicit false
namespace CriticalFK.P283
open CriticalFK.S04 CriticalFK.P99

/-- Bounded moments of the Gamma laws of parameter in `[1,2]`. -/
theorem gamma_three {r : ℝ} (hr : r ∈ Icc (1 : ℝ) 2) :
    ∫⁻ e, ENNReal.ofReal (e ^ (3 : ℝ)) ∂gammaMeasure r 1 ≤ ENNReal.ofReal ((Real.Gamma r)⁻¹ * 30) := by
  have hr0 : 0 < r := by linarith [hr.1]
  have hG := Real.Gamma_pos_of_pos hr0
  have hm : Measurable fun e : ℝ => ENNReal.ofReal (e ^ (3 : ℝ)) := (measurable_id.pow_const _).ennreal_ofReal
  have I : ∀ s : ℝ, 0 < s → IntegrableOn (fun e : ℝ => Real.exp (-e) * e ^ (s - 1)) (Ioi 0) := fun s hs =>
    Real.GammaIntegral_convergent hs
  have G : ∀ s : ℝ, 0 < s → ∫ e in Ioi (0 : ℝ), Real.exp (-e) * e ^ (s - 1) = Real.Gamma s := fun s hs =>
    (Real.Gamma_eq_integral hs).symm
  have hg : Measurable (gammaPDF r 1) := (measurable_gammaPDFReal r 1).ennreal_ofReal
  rw [gammaMeasure, lintegral_withDensity_eq_lintegral_mul _ hg hm]
  calc _ ≤ ∫⁻ e in Ioi (0 : ℝ), ENNReal.ofReal ((Real.Gamma r)⁻¹ *
        (Real.exp (-e) * e ^ ((4 : ℝ) - 1) + Real.exp (-e) * e ^ ((5 : ℝ) - 1))) := by
        rw [← lintegral_indicator measurableSet_Ioi]
        refine lintegral_mono fun e => ?_
        show gammaPDF r 1 e * ENNReal.ofReal (e ^ (3 : ℝ)) ≤ _
        rcases lt_trichotomy e 0 with he | rfl | he
        · rw [gammaPDF_of_neg he, zero_mul]; exact bot_le
        · rw [Real.zero_rpow (by norm_num), ENNReal.ofReal_zero, mul_zero]; exact bot_le
        · rw [indicator_of_mem (show e ∈ Ioi (0 : ℝ) from he), gammaPDF_of_nonneg he.le, ← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have h1 : e ^ (r - 1) * e ^ (3 : ℝ) ≤ e ^ ((4 : ℝ) - 1) + e ^ ((5 : ℝ) - 1) := by
            rw [← Real.rpow_add he]
            rcases le_total e 1 with h | h
            · exact (Real.rpow_le_rpow_of_exponent_ge he h (by linarith [hr.1])).trans
                (le_add_of_nonneg_right (Real.rpow_nonneg he.le _))
            · exact (Real.rpow_le_rpow_of_exponent_le h (by linarith [hr.2])).trans
                (le_add_of_nonneg_left (Real.rpow_nonneg he.le _))
          calc _ = (Real.Gamma r)⁻¹ * (Real.exp (-e) * (e ^ (r - 1) * e ^ (3 : ℝ))) := by
                rw [Real.one_rpow, one_mul]; ring
            _ ≤ (Real.Gamma r)⁻¹ * (Real.exp (-e) * (e ^ ((4 : ℝ) - 1) + e ^ ((5 : ℝ) - 1))) := by gcongr
            _ = _ := by ring
    _ = ENNReal.ofReal ((Real.Gamma r)⁻¹ * 30) := by
        have hi := (I 4 (by norm_num)).add (I 5 (by norm_num))
        have hi2 : IntegrableOn (fun e : ℝ => (Real.Gamma r)⁻¹ *
            (Real.exp (-e) * e ^ ((4 : ℝ) - 1) + Real.exp (-e) * e ^ ((5 : ℝ) - 1))) (Ioi 0) := hi.const_mul _
        rw [← ofReal_integral_eq_lintegral_ofReal hi2]
        · congr 1
          rw [integral_const_mul]
          congr 1
          have := integral_add (I 4 (by norm_num)) (I 5 (by norm_num))
          refine this.trans ?_
          rw [G 4 (by norm_num), G 5 (by norm_num),
            show (4 : ℝ) = ((3 : ℕ) : ℝ) + 1 by norm_num, show (5 : ℝ) = ((4 : ℕ) : ℝ) + 1 by norm_num,
            Real.Gamma_nat_eq_factorial, Real.Gamma_nat_eq_factorial]
          norm_num [Nat.factorial]
        · refine (ae_restrict_mem measurableSet_Ioi).mono fun e (he : 0 < e) => ?_
          show 0 ≤ (Real.Gamma r)⁻¹ * _
          positivity

/-- The identity of the powers. -/
theorem power_split {V A : ℝ} (hV : 0 < V) (hA : 0 < A) (a : ℝ) :
    V ^ (3 / 4 : ℝ) = (V ^ a * (V ^ 2 / A) ^ (3 - a / 2)) ^ (1 / 8 : ℝ) * A ^ (3 / 8 - a / 16) := by
  have h2 : 0 < V ^ 2 / A := by positivity
  have e : ∀ {x : ℝ}, 0 < x → ∀ y, x ^ y = Real.exp (Real.log x * y) := fun hx y => Real.rpow_def_of_pos hx y
  rw [Real.mul_rpow (Real.rpow_nonneg hV.le _) (Real.rpow_nonneg h2.le _), ← Real.rpow_mul hV.le, ← Real.rpow_mul h2.le,
    e hV, e hV, e h2, e hA, ← Real.exp_add, ← Real.exp_add, Real.log_div (by positivity) hA.ne', Real.log_pow]
  congr 1
  push_cast
  ring

/-- **The moment of order 3/4 of the perimeter of weight 2.** -/
theorem perimeter_moment (h : U4_2_untilted_limit)
    (hA : ∃ γ₀ : ℝ, Subcritical γ₀ ∧ ∃ C : ℝ≥0∞, C < ⊤ ∧
      ∀ γ ∈ Ioo γ₀ 2, ∫⁻ ω, shapeArea γ ω ^ (3 / 7 : ℝ) ∂stripNoiseLaw ≤ C) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ᶠ γ in 𝓝[<] (2 : ℝ), ∫⁻ ω, shapePerimeter γ ω ^ (3 / 4 : ℝ) ∂stripNoiseLaw ≤ C := by
  obtain ⟨γ₀, hγ₀, C, hC, hA⟩ := hA
  obtain ⟨q, γ₁, hq, hγ₁, C₁, hC₁, hM, -⟩ := h.2.2.2.2.2.2.1
  obtain ⟨b, hb, Hb⟩ := scale_tendsto h (P98.U4_2_vanishing_tilt_of h)
  have hGa : Tendsto (fun γ => Real.Gamma (shape γ)) (𝓝[<] (2 : ℝ)) (𝓝 1) := by
    have h1 : ContinuousAt Real.Gamma 1 := (Real.differentiableAt_Gamma fun m => by
      have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      linarith).continuousAt
    have := h1.tendsto.comp tendsto_shape
    rwa [Real.Gamma_one] at this
  -- the bound for the negative moment of the ratio
  let D : ℝ≥0∞ := 1 + ENNReal.ofReal ((b / 2) ^ 2)⁻¹ ^ (3 : ℝ) * ENNReal.ofReal 60
  have hD : D < ⊤ := ENNReal.add_lt_top.2 ⟨ENNReal.one_lt_top, ENNReal.mul_lt_top
    (ENNReal.rpow_lt_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top) ENNReal.ofReal_lt_top⟩
  refine ⟨((1 + C₁) * D) ^ (1 / 8 : ℝ) * (1 + C) ^ (7 / 8 : ℝ), ENNReal.mul_lt_top
    (ENNReal.rpow_lt_top_of_nonneg (by norm_num) (ENNReal.mul_lt_top (ENNReal.add_lt_top.2 ⟨ENNReal.one_lt_top, hC₁⟩) hD).ne)
    (ENNReal.rpow_lt_top_of_nonneg (by norm_num) (ENNReal.add_lt_top.2 ⟨ENNReal.one_lt_top, hC⟩).ne), ?_⟩
  filter_upwards [sub_near, Ioo_mem_nhdsLT hγ₀.2, Ioo_mem_nhdsLT hγ₁.2, Hb.eventually (lt_mem_nhds (half_lt_self hb)),
    hGa.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)), P98.exponent_tendsto.eventually (gt_mem_nhds hq),
    P98.exponent_tendsto.eventually (gt_mem_nhds one_pos)] with γ hs h0 h1 hbγ hG haq ha1
  have hγ := sub_mem hs
  set a := exponent γ with ha
  have ha0 : 0 < a := P90.exponent_pos hγ
  set β := boundaryScaleBelow γ
  have hβ : 0 < β := (P90.scale_spec hs).1
  have hval := (h.2.1 γ (Or.inl hs)).2.2
  have mV : Measurable (shapePerimeter γ) := P98.measurable_shapePerimeter h (Or.inl hs)
  have mA : Measurable (shapeArea γ) := measurable_shapeArea γ
  have mR : Measurable (ratio γ) := measurable_ratio h (Or.inl hs)
  set M := perimeterMoment γ with hMd
  have eM : M = ∫⁻ ω, shapePerimeter γ ω ^ a ∂stripNoiseLaw := by
    rw [hMd, perimeterMoment]; simp only [perimeterPower, perimeter_eq hs]; rfl
  have hM1 : M ≤ 1 + C₁ := by
    rw [eM]
    refine (lintegral_mono fun ω => P98.rpow_one_add ha0.le haq.le (shapePerimeter γ ω)).trans ?_
    rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
    gcongr
    exact (lintegral_mono fun ω => le_add_self).trans (hM γ ⟨h1.1, h1.2.le⟩)
  have hMt : M ≠ ⊤ := (hM1.trans_lt (ENNReal.add_lt_top.2 ⟨ENNReal.one_lt_top, hC₁⟩)).ne
  have hM0 : M ≠ 0 := by
    rw [eM]
    intro h0
    rw [lintegral_eq_zero_iff (mV.pow_const a)] at h0
    obtain ⟨ω, h2, h3⟩ := (h0.and hval).exists
    exact (ENNReal.rpow_pos h3.2.2.1 h3.2.2.2.ne).ne' h2
  -- the inverse ratio
  let k : ℝ := 3 - a / 2
  have hk0 : 0 ≤ k := by show 0 ≤ 3 - a / 2; linarith
  have hk3 : k ≤ 3 := by show 3 - a / 2 ≤ 3; linarith
  let U : StripNoise → ℝ≥0∞ := fun ω => ENNReal.ofReal (ratio γ ω)⁻¹ ^ k
  have mU : Measurable U := mR.inv.ennreal_ofReal.pow_const k
  have hU : ∫⁻ ω, U ω ∂diskTilt γ ≤ D := by
    have mg : Measurable fun x : ℝ => ENNReal.ofReal x⁻¹ ^ k := measurable_inv.ennreal_ofReal.pow_const k
    have md : Measurable fun e : ℝ => β ^ 2 / e := measurable_const.div measurable_id
    have hr := shape_mem hs
    have hPr : IsProbabilityMeasure (gammaMeasure (shape γ) 1) :=
      isProbabilityMeasure_gammaMeasure (by linarith [hr.1]) one_pos
    calc ∫⁻ ω, U ω ∂diskTilt γ = ∫⁻ x, ENNReal.ofReal x⁻¹ ^ k ∂(diskTilt γ).map (ratio γ) := (lintegral_map mg mR).symm
      _ = ∫⁻ e, ENNReal.ofReal (β ^ 2 / e)⁻¹ ^ k ∂gammaMeasure (shape γ) 1 := by
          rw [law_ratio h hs, P90.areaLaw_gamma _ hβ, lintegral_map mg md]
      _ ≤ ∫⁻ e, (1 + ENNReal.ofReal ((b / 2) ^ 2)⁻¹ ^ (3 : ℝ) * ENNReal.ofReal (e ^ (3 : ℝ))) ∂gammaMeasure (shape γ) 1 := by
          refine lintegral_mono fun e => (P98.rpow_one_add hk0 hk3 _).trans (add_le_add le_rfl ?_)
          rcases le_or_gt e 0 with he | he
          · rw [ENNReal.ofReal_of_nonpos (inv_nonpos.2 (div_nonpos_of_nonneg_of_nonpos (by positivity) he)),
              ENNReal.zero_rpow_of_pos (by norm_num)]
            exact bot_le
          · rw [← ENNReal.ofReal_rpow_of_pos he, ← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
              ← ENNReal.ofReal_mul (by positivity)]
            refine ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal ?_) (by norm_num)
            rw [inv_div, div_eq_inv_mul]
            gcongr
      _ = 1 + ENNReal.ofReal ((b / 2) ^ 2)⁻¹ ^ (3 : ℝ) * ∫⁻ e, ENNReal.ofReal (e ^ (3 : ℝ)) ∂gammaMeasure (shape γ) 1 := by
          have m3 : Measurable fun e : ℝ => ENNReal.ofReal (e ^ (3 : ℝ)) := (measurable_id.pow_const _).ennreal_ofReal
          rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one, lintegral_const_mul _ m3]
      _ ≤ D := by
          refine add_le_add le_rfl (mul_le_mul_right ((gamma_three hr).trans (ENNReal.ofReal_le_ofReal ?_)) _)
          have : (Real.Gamma (shape γ))⁻¹ ≤ 2 := by
            rw [inv_le_comm₀ (by linarith) two_pos]; linarith
          linarith
  have hVU : ∫⁻ ω, shapePerimeter γ ω ^ a * U ω ∂stripNoiseLaw ≤ (1 + C₁) * D := by
    have e1 : ∫⁻ ω, U ω ∂diskTilt γ = ∫⁻ ω, shapePerimeter γ ω ^ a / M * U ω ∂stripNoiseLaw := by
      have mp : Measurable fun ω => perimeterPower γ ω / perimeterMoment γ :=
        ((P90.measurable_perimeter γ).pow_const _).div_const _
      rw [diskTilt, lintegral_withDensity_eq_lintegral_mul _ mp mU]
      simp only [Pi.mul_apply, perimeterPower, perimeter_eq hs]
      rfl
    have e2 : ∫⁻ ω, shapePerimeter γ ω ^ a * U ω ∂stripNoiseLaw = M * ∫⁻ ω, U ω ∂diskTilt γ := by
      rw [e1, ← lintegral_const_mul' _ _ hMt]
      refine lintegral_congr fun ω => ?_
      rw [← mul_assoc, ENNReal.mul_div_cancel hM0 hMt]
    rw [e2]
    exact mul_le_mul' hM1 hU
  -- Hölder
  have hH := P97.holder_split (P := stripNoiseLaw) (D := fun ω => shapePerimeter γ ω ^ a * U ω)
    ((mV.pow_const a).mul mU) (A := shapeArea γ) mA.aemeasurable (s := 8 / 7) (t := 8)
    (by rw [Real.holderConjugate_iff]; constructor <;> norm_num) (3 / 8 - a / 16)
  have hA2 : ∫⁻ ω, shapeArea γ ω ^ ((3 / 8 - a / 16) * (8 / 7)) ∂stripNoiseLaw ≤ 1 + C := by
    refine (lintegral_mono fun ω => P98.rpow_one_add (s := 3 / 7) (by nlinarith) (by nlinarith) (shapeArea γ ω)).trans ?_
    rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
    gcongr
    exact hA γ h0
  calc ∫⁻ ω, shapePerimeter γ ω ^ (3 / 4 : ℝ) ∂stripNoiseLaw
      = ∫⁻ ω, (shapePerimeter γ ω ^ a * U ω) ^ (1 / 8 : ℝ) * shapeArea γ ω ^ (3 / 8 - a / 16) ∂stripNoiseLaw := by
        refine lintegral_congr_ae (hval.mono fun ω hω => ?_)
        have v0 := ENNReal.toReal_pos hω.2.2.1.ne' hω.2.2.2.ne
        have a0 := ENNReal.toReal_pos hω.1.ne' hω.2.1.ne
        have r0 : (ratio γ ω)⁻¹ = (shapePerimeter γ ω).toReal ^ 2 / (shapeArea γ ω).toReal := by rw [ratio, inv_div]
        show shapePerimeter γ ω ^ (3 / 4 : ℝ) = (shapePerimeter γ ω ^ a * ENNReal.ofReal (ratio γ ω)⁻¹ ^ k) ^ (1 / 8 : ℝ) *
          shapeArea γ ω ^ (3 / 8 - a / 16)
        rw [r0]
        generalize hv : (shapePerimeter γ ω).toReal = v at v0
        generalize hα : (shapeArea γ ω).toReal = α at a0
        rw [← ENNReal.ofReal_toReal hω.2.2.2.ne, ← ENNReal.ofReal_toReal hω.2.1.ne, hv, hα, ENNReal.ofReal_rpow_of_pos v0,
          ENNReal.ofReal_rpow_of_pos v0, ENNReal.ofReal_rpow_of_pos (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_rpow_of_pos (by positivity), ENNReal.ofReal_rpow_of_pos a0, ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        exact power_split v0 a0 a
    _ ≤ _ := hH
    _ ≤ _ := by
        rw [show (1 : ℝ) / (8 / 7) = 7 / 8 by norm_num]
        exact mul_le_mul' (ENNReal.rpow_le_rpow hVU (by norm_num)) (ENNReal.rpow_le_rpow hA2 (by norm_num))

end CriticalFK.P283
