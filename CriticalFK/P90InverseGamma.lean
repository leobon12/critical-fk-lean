import CriticalFK.S04Defs
import MoT.S26TR16A

/-! P90, the inverse-Gamma density: change of variables, scaling, uniqueness of the scale, and the
lifetime density of the library in this normalization. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal
namespace CriticalFK.P90

open CriticalFK.S04

def realDensity (r s v : ℝ) : ℝ := s ^ (2 * r) / Real.Gamma r * v ^ (-1 - r) * Real.exp (-(s ^ 2) / v)

theorem areaDensity_pos {r s v : ℝ} (hv : 0 < v) : areaDensity r s v = ENNReal.ofReal (realDensity r s v) := by
  simp only [areaDensity, hv, ite_true, realDensity]

theorem areaDensity_nonpos {r s v : ℝ} (hv : v ≤ 0) : areaDensity r s v = 0 := by
  simp only [areaDensity, not_lt.2 hv, ite_false]

theorem measurable_areaDensity (r s : ℝ) : Measurable (areaDensity r s) := by
  unfold areaDensity
  exact Measurable.ite measurableSet_Ioi (by fun_prop) measurable_const

theorem realDensity_pos {r s v : ℝ} (hr : 0 < r) (hs : 0 < s) (hv : 0 < v) : 0 < realDensity r s v := by
  have := Real.Gamma_pos_of_pos hr
  unfold realDensity
  positivity

theorem jacobian {r s e : ℝ} (hs : 0 < s) (he : 0 < e) :
    |-(s ^ 2 / e ^ 2)| * realDensity r s (s ^ 2 / e) = gammaPDFReal r 1 e := by
  have hq : 0 < s ^ 2 / e := by positivity
  have h1 : (s ^ 2 / e) ^ (-1 - r) = s ^ (-(2 : ℝ) - 2 * r) * e ^ (1 + r) := by
    rw [Real.div_rpow (by positivity) he.le, div_eq_mul_inv, ← Real.rpow_neg he.le, ← Real.rpow_natCast,
      ← Real.rpow_mul hs.le]
    congr 2 <;> push_cast <;> ring
  have h2 : s ^ 2 * (s ^ (2 * r) * s ^ (-(2 : ℝ) - 2 * r)) = 1 := by
    rw [← Real.rpow_add hs, ← Real.rpow_natCast, ← Real.rpow_add hs]
    rw [show ((2 : ℕ) : ℝ) + (2 * r + (-(2 : ℝ) - 2 * r)) = 0 by push_cast; ring, Real.rpow_zero]
  have h3 : e ^ (1 + r) / e ^ 2 = e ^ (r - 1) := by
    rw [← Real.rpow_natCast, ← Real.rpow_sub he]
    congr 1; push_cast; ring
  have h4 : -(s ^ 2) / (s ^ 2 / e) = -(1 * e) := by field_simp
  rw [abs_neg, abs_of_pos (by positivity), realDensity, h1, h4, gammaPDFReal, ite_eq_left he.le, Real.one_rpow, ← h3]
  calc _ = (s ^ 2 * (s ^ (2 * r) * s ^ (-(2 : ℝ) - 2 * r))) *
        (1 / Real.Gamma r * (e ^ (1 + r) / e ^ 2) * Real.exp (-(1 * e))) := by ring
    _ = _ := by rw [h2, one_mul]

theorem image_inv {s : ℝ} (hs : 0 < s) : (fun e : ℝ => s ^ 2 / e) '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
  ext v
  constructor
  · rintro ⟨e, he, rfl⟩
    exact div_pos (pow_pos hs 2) (mem_Ioi.1 he)
  · intro hv
    have hv : 0 < v := hv
    exact ⟨s ^ 2 / v, div_pos (pow_pos hs 2) hv, by field_simp⟩

/-- The area law is the law of `s²/E` for a Gamma variable `E`. -/
theorem areaLaw_gamma {s : ℝ} (r : ℝ) (hs : 0 < s) :
    diskAreaLaw r s = (gammaMeasure r 1).map (fun e => s ^ 2 / e) := by
  have hf : Measurable fun e : ℝ => s ^ 2 / e := measurable_const.div measurable_id
  ext B hB
  have hi : Measurable (B.indicator (1 : ℝ → ℝ≥0∞)) := measurable_one.indicator hB
  rw [← lintegral_indicator_one hB, ← lintegral_indicator_one hB, lintegral_map hi hf, diskAreaLaw, gammaMeasure,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_areaDensity r s) hi]
  have h0 : ∫⁻ e, B.indicator (1 : ℝ → ℝ≥0∞) (s ^ 2 / e) ∂volume.withDensity (gammaPDF r 1) =
      ∫⁻ e, (gammaPDF r 1 * (B.indicator (1 : ℝ → ℝ≥0∞) ∘ fun e : ℝ => s ^ 2 / e) : ℝ → ℝ≥0∞) e :=
    lintegral_withDensity_eq_lintegral_mul _ (measurable_gammaPDFReal r 1).ennreal_ofReal (hi.comp hf)
  rw [h0]
  have h1 : ∫⁻ v, (areaDensity r s * B.indicator (1 : ℝ → ℝ≥0∞) : ℝ → ℝ≥0∞) v = ∫⁻ v in Ioi 0, (areaDensity r s * B.indicator (1 : ℝ → ℝ≥0∞) : ℝ → ℝ≥0∞) v := by
    refine (setLIntegral_eq_of_support_subset fun v hv => ?_).symm
    by_contra h
    exact hv (by rw [Pi.mul_apply, areaDensity_nonpos (not_lt.1 h), zero_mul])
  have h2 : ∫⁻ e, (gammaPDF r 1 * (B.indicator (1 : ℝ → ℝ≥0∞) ∘ fun e : ℝ => s ^ 2 / e) : ℝ → ℝ≥0∞) e =
      ∫⁻ e in Ioi 0, (gammaPDF r 1 * (B.indicator (1 : ℝ → ℝ≥0∞) ∘ fun e : ℝ => s ^ 2 / e) : ℝ → ℝ≥0∞) e := by
    rw [Measure.restrict_congr_set (Ioi_ae_eq_Ici (a := (0 : ℝ)))]
    refine (setLIntegral_eq_of_support_subset fun v hv => ?_).symm
    by_contra h
    exact hv (by rw [Pi.mul_apply, gammaPDF_of_neg (not_le.1 h), zero_mul])
  refine h1.trans (Eq.trans ?_ h2.symm)
  conv_lhs => rw [← image_inv hs]
  rw [lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi (f' := fun e => -(s ^ 2 / e ^ 2))]
  · refine setLIntegral_congr_fun measurableSet_Ioi fun e he => ?_
    have he : 0 < e := he
    simp only [Pi.mul_apply, Function.comp_apply]
    rw [areaDensity_pos (div_pos (by positivity) he), ← mul_assoc, ← ENNReal.ofReal_mul (abs_nonneg _), jacobian hs he]
    rfl
  · intro e he
    have he : e ≠ 0 := ne_of_gt he
    have := (hasDerivAt_inv he).const_mul (s ^ 2)
    simp only [← div_eq_mul_inv] at this
    refine (this.congr_deriv ?_).hasDerivWithinAt
    field_simp
  · intro a ha b hb e
    have ha : 0 < a := ha
    have hb : 0 < b := hb
    have e : s ^ 2 / a = s ^ 2 / b := e
    field_simp at e
    exact e.symm

theorem areaLaw_probability {r s : ℝ} (hr : 0 < r) (hs : 0 < s) : IsProbabilityMeasure (diskAreaLaw r s) := by
  have := isProbabilityMeasure_gammaMeasure hr one_pos
  rw [areaLaw_gamma r hs]
  exact (Measure.isProbabilityMeasure_map_iff (measurable_const.div measurable_id).aemeasurable).2 this

theorem areaLaw_scale (r : ℝ) {s c : ℝ} (hs : 0 < s) (hc : 0 < c) :
    (diskAreaLaw r s).map (fun v => c ^ 2 * v) = diskAreaLaw r (c * s) := by
  have hf : Measurable fun e : ℝ => s ^ 2 / e := measurable_const.div measurable_id
  rw [areaLaw_gamma r hs, areaLaw_gamma r (mul_pos hc hs), Measure.map_map (measurable_const_mul _) hf]
  congr 1
  funext e
  simp only [Function.comp_apply, mul_pow, mul_div_assoc]

theorem exists_mem_of_ae {p : ℝ → Prop} (h : ∀ᵐ v : ℝ, p v) {a b : ℝ} (hab : a < b) : ∃ v ∈ Ioo a b, p v := by
  have : NeZero (volume.restrict (Ioo a b)) :=
    ⟨by rw [Ne, Measure.restrict_eq_zero, Real.volume_Ioo]; exact (ENNReal.ofReal_pos.2 (sub_pos.2 hab)).ne'⟩
  obtain ⟨v, h1, h2⟩ := ((ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := a) (b := b))).and
    (ae_restrict_of_ae h)).exists
  exact ⟨v, h1, h2⟩

theorem log_density {r s v : ℝ} (hr : 0 < r) (hs : 0 < s) (hv : 0 < v) :
    Real.log (realDensity r s v) =
      2 * r * Real.log s - Real.log (Real.Gamma r) + (-1 - r) * Real.log v - s ^ 2 / v := by
  have h1 := Real.Gamma_pos_of_pos hr
  have h2 : 0 < s ^ (2 * r) := Real.rpow_pos_of_pos hs _
  have h3 : 0 < v ^ (-1 - r) := Real.rpow_pos_of_pos hv _
  rw [realDensity, Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_mul (by positivity) h3.ne',
    Real.log_div h2.ne' h1.ne', Real.log_exp, Real.log_rpow hs, Real.log_rpow hv, neg_div]
  ring

/-- The law determines the positive scale. -/
theorem areaLaw_injective {r s t : ℝ} (hr : 0 < r) (hs : 0 < s) (ht : 0 < t)
    (h : diskAreaLaw r s = diskAreaLaw r t) : s = t := by
  have hP := areaLaw_probability hr hs
  have hf : ∫⁻ v, areaDensity r s v ≠ ⊤ := by
    have := hP.measure_univ
    rw [diskAreaLaw, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at this
    rw [this]; exact ENNReal.one_ne_top
  have hae := (withDensity_eq_iff (measurable_areaDensity r s).aemeasurable
    (measurable_areaDensity r t).aemeasurable hf).1 h
  have key : ∀ v, 0 < v → areaDensity r s v = areaDensity r t v →
      2 * r * Real.log s - s ^ 2 / v = 2 * r * Real.log t - t ^ 2 / v := fun v hv e => by
    rw [areaDensity_pos hv, areaDensity_pos hv,
      ENNReal.ofReal_eq_ofReal_iff (realDensity_pos hr hs hv).le (realDensity_pos hr ht hv).le] at e
    have := congrArg Real.log e
    rw [log_density hr hs hv, log_density hr ht hv] at this
    linarith
  obtain ⟨u, hu, eu⟩ := exists_mem_of_ae hae (show (1 : ℝ) < 2 by norm_num)
  obtain ⟨w, hw, ew⟩ := exists_mem_of_ae hae (show (3 : ℝ) < 4 by norm_num)
  have u0 : 0 < u := by linarith [hu.1]
  have w0 : 0 < w := by linarith [hw.1]
  have k1 := key u u0 eu
  have k2 := key w w0 ew
  have hd : u⁻¹ - w⁻¹ ≠ 0 := (sub_pos.2 (inv_strictAnti₀ u0 (by linarith [hu.2, hw.1]))).ne'
  have k3 : s ^ 2 * (u⁻¹ - w⁻¹) = t ^ 2 * (u⁻¹ - w⁻¹) := by
    simp only [div_eq_mul_inv] at k1 k2
    linarith
  exact (sq_eq_sq₀ hs.le ht.le).1 (mul_right_cancel₀ hd k3)

/-- The lifetime density of the library is the same law. -/
theorem densLaw_eq {p ρ : ℝ} (hp : 0 < p) (hρ : 0 < ρ) :
    MoT.S26TR16.densLaw p ρ = diskAreaLaw p (ρ / √2) := by
  have h2 : 0 < √2 := Real.sqrt_pos.2 two_pos
  have hs : 0 < ρ / √2 := div_pos hρ h2
  have hsq : (ρ / √2) ^ 2 = ρ ^ 2 / 2 := by rw [div_pow, Real.sq_sqrt zero_le_two]
  have hG := Real.Gamma_pos_of_pos hp
  have hS : 0 < (ρ / √2) ^ (2 * p) := Real.rpow_pos_of_pos hs _
  set c : ℝ := Real.pi * MoT.Lev.bConst p / 2 * ρ ^ (2 * p) * (Real.Gamma p / (ρ / √2) ^ (2 * p)) with hc
  have hc0 : 0 ≤ c := by
    have := MoT.S26TR16.bConst_pos hp
    have := Real.pi_pos
    positivity
  have e : ∀ v, 0 < v → MoT.Sk24.lifeDens p ρ v = c * realDensity p (ρ / √2) v := fun v hv => by
    rw [MoT.Sk24.lifeDens, realDensity, hsq, hc, show -ρ ^ 2 / (2 * v) = -(ρ ^ 2 / 2) / v by field_simp,
      show -p - 1 = -1 - p by ring]
    field_simp
  have h1 : MoT.S26TR16.densLaw p ρ = ENNReal.ofReal c • diskAreaLaw p (ρ / √2) := by
    rw [MoT.S26TR16.densLaw, diskAreaLaw, ← withDensity_smul _ (measurable_areaDensity _ _),
      ← withDensity_indicator measurableSet_Ioi]
    congr 1
    funext v
    by_cases hv : 0 < v
    · rw [indicator_of_mem (show v ∈ Ioi (0 : ℝ) from hv), e v hv, Pi.smul_apply, smul_eq_mul, areaDensity_pos hv,
        ENNReal.ofReal_mul hc0]
    · rw [indicator_of_notMem (show v ∉ Ioi (0 : ℝ) from hv), Pi.smul_apply, areaDensity_nonpos (not_lt.1 hv), smul_zero]
  have h3 := MoT.S26TR16.densLaw_univ hp hρ
  rw [h1, Measure.smul_apply, (areaLaw_probability hp hs).measure_univ, smul_eq_mul, mul_one] at h3
  rw [h1, h3, one_smul]

end CriticalFK.P90
