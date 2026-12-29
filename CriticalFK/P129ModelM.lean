import CriticalFK.P129ModelC
import CriticalFK.P93CoarseTilt
import CriticalFK.P96Circle

/-! Inverse moments of the mass of the interval `(1,2)`, and the ratio of the coarse part. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc
open scoped ENNReal
namespace CriticalFK.P129
open CriticalFK.S06 CriticalFK.S04

theorem tilt_zero : gaussianTilt 0 0 0 = pinnedLaw := by
  unfold gaussianTilt
  have : (fun h : PlaneField => ENNReal.ofReal (Real.exp (0 * semicircleAverage h 0 0 - 0 ^ 2 * averageVariance 0 0 / 2))) = 1 := by
    funext h; simp
  rw [this, withDensity_one]

theorem exp_avg (hct : U4_2_coarse_tilt) (lam : ℝ) :
    ∫⁻ h, ENNReal.ofReal (Real.exp (lam * semicircleAverage h 0 0)) ∂pinnedLaw ≠ ⊤ := by
  obtain ⟨γ₀, hγ₀, C, -, hb⟩ := hct 1 |lam| 1 2 one_pos (abs_nonneg _) one_pos (by norm_num)
  have h1 := (hb 2 ⟨hγ₀.2, le_rfl⟩ 0 le_rfl 0 (by constructor <;> norm_num) 1 2 le_rfl (by norm_num) le_rfl (by norm_num) lam le_rfl).1
  have h2 := h1.measure_univ
  rw [gaussianTilt, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h2
  have e : (fun h : PlaneField => ENNReal.ofReal (Real.exp (lam * semicircleAverage h 0 0))) = fun h =>
      ENNReal.ofReal (Real.exp (lam ^ 2 * averageVariance 0 0 / 2)) *
        ENNReal.ofReal (Real.exp (lam * semicircleAverage h 0 0 - lam ^ 2 * averageVariance 0 0 / 2)) := by
    funext h
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]; congr 2; ring
  rw [e, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, h2, mul_one]
  exact ENNReal.ofReal_ne_top

theorem mass_as (γ : ℝ) (h : PlaneField) : modelBoundary γ h (Ioo 1 2) =
    coarseMass γ 0 0 1 2 h * ENNReal.ofReal (Real.exp (γ / 2 * semicircleAverage h 0 0)) := by
  unfold coarseMass modelBoundary
  simp only [neg_zero, Real.exp_zero, mul_one, zero_add, mul_zero, sub_zero]
  exact (ENNReal.div_mul_cancel (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne' ENNReal.ofReal_ne_top).symm

theorem coarseMass_meas (γ : ℝ) : Measurable fun h => coarseMass γ 0 0 1 2 h := by
  unfold coarseMass
  refine (mass_meas γ _ _).div ?_
  exact (Real.measurable_exp.comp (((P96.measurable_semicircle 0 0).sub_const _).const_mul _)).ennreal_ofReal

theorem mul_exp_rpow (x : ℝ≥0∞) (c s : ℝ) : (x * ENNReal.ofReal (Real.exp c)) ^ s = x ^ s * ENNReal.ofReal (Real.exp (c * s)) := by
  have h0 : ENNReal.ofReal (Real.exp c) ≠ 0 := (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
  rw [ENNReal.mul_rpow_eq_ite]
  simp only [h0, ENNReal.ofReal_ne_top, and_false, or_false, false_and, ite_false]
  rw [ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul]

/-- **Inverse moments of the mass.** -/
theorem mass_inv (hct : U4_2_coarse_tilt) {q : ℝ} (hq : 0 < q) : ∃ γ₀ : ℝ, Subcritical γ₀ ∧ ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
    ∀ γ ∈ Ioc γ₀ 2, ∫⁻ h, modelBoundary γ h (Ioo 1 2) ^ (-q) ∂pinnedLaw ≤ C := by
  obtain ⟨γ₀, hγ₀, C, hC, hb⟩ := hct (2 * q) 0 1 2 (by positivity) le_rfl one_pos (by norm_num)
  have hlow : 0 < γ₀ := lt_of_le_of_lt (Real.sqrt_nonneg _) hγ₀.1
  set E : ℝ≥0∞ := (∫⁻ h, ENNReal.ofReal (Real.exp (2 * q * semicircleAverage h 0 0)) ∂pinnedLaw) +
    ∫⁻ h, ENNReal.ofReal (Real.exp (-(2 * q) * semicircleAverage h 0 0)) ∂pinnedLaw with hE
  have hEt : E ≠ ⊤ := ENNReal.add_ne_top.2 ⟨exp_avg hct _, exp_avg hct _⟩
  refine ⟨γ₀, hγ₀, C ^ (1 / 2 : ℝ) * E ^ (1 / 2 : ℝ),
    ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hC.ne) (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hEt), fun γ hγ => ?_⟩
  have hγ0 : 0 < γ := hlow.trans hγ.1
  have h1 := (hb γ hγ 0 le_rfl 0 (by constructor <;> norm_num) 1 2 le_rfl (by norm_num) le_rfl (by norm_num) 0 (by simp)).2
  rw [tilt_zero] at h1
  have ma := P96.measurable_semicircle 0 0
  have m2 : Measurable fun h => ENNReal.ofReal (Real.exp (-(q * (γ / 2)) * semicircleAverage h 0 0)) :=
    (Real.measurable_exp.comp (ma.const_mul _)).ennreal_ofReal
  have e : ∀ h, modelBoundary γ h (Ioo 1 2) ^ (-q) = coarseMass γ 0 0 1 2 h ^ (-q) *
      ENNReal.ofReal (Real.exp (-(q * (γ / 2)) * semicircleAverage h 0 0)) := fun h => by
    rw [mass_as, mul_exp_rpow]
    congr 3; ring
  simp only [e]
  refine (P125.cs ((coarseMass_meas γ).pow_const _).aemeasurable m2.aemeasurable).trans ?_
  refine mul_le_mul' (ENNReal.rpow_le_rpow ?_ (by norm_num)) (ENNReal.rpow_le_rpow ?_ (by norm_num))
  · refine le_trans (le_of_eq (lintegral_congr fun h => ?_)) h1
    rw [← ENNReal.rpow_mul]; congr 1; ring
  · have m3 : Measurable fun h : PlaneField => ENNReal.ofReal (Real.exp (2 * q * semicircleAverage h 0 0)) :=
      (Real.measurable_exp.comp (ma.const_mul _)).ennreal_ofReal
    rw [hE, ← lintegral_add_left m3]
    refine lintegral_mono fun h => ?_
    rw [ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul]
    set s := semicircleAverage h 0 0
    have hg : γ / 2 ≤ 1 := by linarith [hγ.2]
    have hc : 0 ≤ q * γ := by positivity
    have hc' : q * γ ≤ 2 * q := by nlinarith [hγ.2]
    rcases le_total 0 s with hs | hs
    · refine le_trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)) le_self_add
      nlinarith [mul_nonneg hc hs, mul_nonneg hq.le hs]
    · refine le_trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)) le_add_self
      nlinarith [mul_nonneg (sub_nonneg.2 hc') (neg_nonneg.2 hs)]

/-- Small inverse powers are bounded by large ones. -/
theorem inv_pow_le {s q : ℝ} (hs : 0 ≤ s) (hsq : s ≤ q) (x : ℝ≥0∞) : x ^ (-s) ≤ 1 + x ^ (-q) := by
  rw [ENNReal.rpow_neg, ENNReal.rpow_neg, ← ENNReal.inv_rpow, ← ENNReal.inv_rpow]
  rcases le_total x⁻¹ 1 with h | h
  · exact (ENNReal.rpow_le_one h hs).trans le_self_add
  · exact (ENNReal.rpow_le_rpow_of_exponent_le h hsq).trans le_add_self

/-- **The coarse ratio has uniform moments.** -/
theorem coarse_ratio (hct : U4_2_coarse_tilt) {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1) {p : ℝ} (hp : 0 < p) :
    ∃ γ₀ ∈ Ioo gamma0 (2 : ℝ), ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ γ ∈ Ioc γ₀ 2,
      ∫⁻ h, (coarseIn Bx (modelProxy γ h) / modelBoundary γ h (Ioo 1 2) ^ alpha γ θ) ^ p ∂pinnedLaw ≤ C := by
  have hP := P128.pinned_gauss.prob
  obtain ⟨g1, g2, g3, -⟩ := gamma0_spec
  set q : ℝ := 2 * p * (2 * xi0 / gamma0) with hq
  have hq0 : 0 < q := by positivity
  obtain ⟨γ₁, hγ₁, C₁, hC₁, h1⟩ := mass_inv hct hq0
  obtain ⟨C₂, hC₂, h2⟩ := coarse_moment (p := 2 * p) (by positivity)
  refine ⟨max γ₁ ((gamma0 + 2) / 2), ⟨lt_max_of_lt_right (by linarith), max_lt hγ₁.2 (by linarith)⟩,
    C₂ ^ (1 / 2 : ℝ) * (1 + C₁) ^ (1 / 2 : ℝ), ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hC₂)
      (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, hC₁⟩)), fun γ hγ => ?_⟩
  have hγ1 : γ ∈ Ioc γ₁ 2 := ⟨(le_max_left _ _).trans_lt hγ.1, hγ.2⟩
  have hγ2 : γ ∈ Ioc gamma0 2 := ⟨lt_of_lt_of_le (by linarith) ((le_max_right _ _).trans hγ.1.le), hγ.2⟩
  have hγ0 : 0 < γ := g1.trans hγ2.1
  have ha : 0 ≤ alpha γ θ := by unfold alpha S06.beta; have := hθ.1.le; positivity
  have ha' : alpha γ θ ≤ 2 * xi0 / gamma0 := by
    unfold alpha S06.beta
    refine (mul_le_of_le_one_left (by positivity) hθ.2.le).trans ?_
    exact div_le_div_of_nonneg_left (by positivity) g1 hγ2.1.le
  have e : ∀ h, (coarseIn Bx (modelProxy γ h) / modelBoundary γ h (Ioo 1 2) ^ alpha γ θ) ^ p =
      coarseIn Bx (modelProxy γ h) ^ p * modelBoundary γ h (Ioo 1 2) ^ (-(alpha γ θ * p)) := fun h => by
    rw [div_eq_mul_inv, ENNReal.mul_rpow_of_nonneg _ _ hp.le, ENNReal.inv_rpow, ← ENNReal.rpow_mul, ENNReal.rpow_neg]
  simp only [e]
  refine (P125.cs ((coarse_aem γ).pow_const _) ((mass_meas γ 1 2).pow_const _).aemeasurable).trans ?_
  refine mul_le_mul' (ENNReal.rpow_le_rpow ?_ (by norm_num)) (ENNReal.rpow_le_rpow ?_ (by norm_num))
  · refine le_trans (le_of_eq (lintegral_congr fun h => ?_)) (h2 γ hγ2)
    rw [← ENNReal.rpow_mul]; congr 1; ring
  · calc _ ≤ ∫⁻ h, (1 + modelBoundary γ h (Ioo 1 2) ^ (-q)) ∂pinnedLaw := by
          refine lintegral_mono fun h => ?_
          rw [← ENNReal.rpow_mul, show -(alpha γ θ * p) * 2 = -(2 * p * alpha γ θ) by ring]
          exact inv_pow_le (by positivity) (by rw [hq]; gcongr) _
      _ ≤ _ := by
          rw [lintegral_add_left measurable_const, lintegral_one, measure_univ]
          exact add_le_add le_rfl (h1 γ hγ1)

end CriticalFK.P129
