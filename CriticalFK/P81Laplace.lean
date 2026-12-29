import CriticalFK.S03StatementsVolume
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Arcosh
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-! The Laplace transform of the inverse exponential law. -/
noncomputable section
open Real MeasureTheory Filter Set
open scoped Topology ENNReal

namespace CriticalFK.P81
open S03

lemma cosh_bound (t : ℝ) : 1+t^2 ≤ cosh t^2 := by
  have h1 := self_le_sinh_iff (x := |t|) |>.mpr (abs_nonneg t)
  have h2 : t^2 ≤ sinh t^2 := by
    rw [← sq_abs t, ← sq_abs (sinh t), abs_sinh]
    gcongr
  nlinarith [cosh_sq t]

lemma sq_exp_bound {y : ℝ} (hy : 0 ≤ y) : y^4*exp (-y) ≤ 24 := by
  have h := pow_div_factorial_le_exp y hy 4
  rw [exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos y)]
  norm_num [Nat.factorial] at h
  linarith

/-- Every continuous function below `C cosh²` is integrable against `e^{-z cosh t}`. -/
lemma cosh_integrable {z C : ℝ} (hz : 0 < z) {g : ℝ → ℝ} (hg : Continuous g)
    (hb : ∀ t, |g t| ≤ C*cosh t^2) :
    Integrable (fun t => g t*exp (-(z*cosh t))) := by
  have hC : 0 ≤ C := by
    have := (abs_nonneg _).trans (hb 0)
    simpa using this
  refine ((integrable_inv_one_add_sq).const_mul (C*(24/z^4))).mono'
    (by fun_prop) (Eventually.of_forall fun t => ?_)
  have hch := cosh_pos t
  have h1 := sq_exp_bound (mul_pos hz hch).le
  rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (exp_pos _).le]
  calc _ ≤ C*cosh t^2*exp (-(z*cosh t)) := by gcongr; exact hb t
    _ = C*(((z*cosh t)^4*exp (-(z*cosh t)))/z^4)*(cosh t^2)⁻¹ := by field_simp
    _ ≤ C*(24/z^4)*(1+t^2)⁻¹ := by
      gcongr
      exact cosh_bound t

lemma abs_sinh_le (t : ℝ) : |sinh t| ≤ cosh t^2 := by
  have h1 := one_le_cosh t
  apply abs_le_of_sq_le_sq _ (by positivity)
  nlinarith [cosh_sq t, mul_nonneg (sub_nonneg.mpr h1) (sq_nonneg (cosh t)),
    pow_le_pow_right₀ h1 (show 2 ≤ 4 by norm_num)]

/-- The two hyperbolic integrals agree: the difference is an exact derivative. -/
lemma hyperbolic_identity {z : ℝ} (hz : 0 < z) :
    (∫ t, z/2*exp t*exp (-(z*cosh t))) =
      ∫ t, z^2/2*sinh t^2*exp (-(z*cosh t)) := by
  have hi1 : Integrable (fun t => z/2*exp t*exp (-(z*cosh t))) := by
    apply cosh_integrable (C := z) hz (by fun_prop)
    intro t
    have h1 := one_le_cosh t
    have h2 : exp t = cosh t+sinh t := (cosh_add_sinh t).symm
    have h3 := (abs_le.mp (abs_sinh_le t)).2
    rw [abs_of_nonneg (by positivity), h2]
    have : cosh t+sinh t ≤ 2*cosh t^2 := by nlinarith
    nlinarith
  have hi2 : Integrable (fun t => z^2/2*sinh t^2*exp (-(z*cosh t))) := by
    apply cosh_integrable (C := z^2/2) hz (by fun_prop)
    intro t
    rw [abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (by linarith [cosh_sq t]) (by positivity)
  have hi3 : Integrable (fun t => (z*sinh t-1)/2*exp (-(z*cosh t))) := by
    apply cosh_integrable (C := z+1) hz (by fun_prop)
    intro t
    have h1 := one_le_cosh t
    have h3 := abs_le.mp (abs_sinh_le t)
    rw [abs_le]
    constructor <;> nlinarith [mul_le_mul_of_nonneg_left h3.1 hz.le,
      mul_le_mul_of_nonneg_left h3.2 hz.le, mul_nonneg hz.le (sq_nonneg (cosh t))]
  rw [← sub_eq_zero, ← integral_sub hi1 hi2]
  apply integral_eq_zero_of_hasDerivAt_of_integrable
    (f := fun t => (z*sinh t-1)/2*exp (-(z*cosh t))) _ (hi1.sub hi2) hi3
  intro t
  have h1 := (((hasDerivAt_sinh t).const_mul z).sub_const 1).div_const 2
  have h2 := ((hasDerivAt_cosh t).const_mul z).neg.exp
  refine (h1.mul h2).congr_deriv ?_
  simp only [Pi.neg_apply, Pi.sub_apply]
  rw [← cosh_add_sinh t]
  ring

lemma left_integral {z : ℝ} (hz : 0 < z) :
    (∫ u in Ioi (0:ℝ), exp (-u-z^2/4/u)) = ∫ t, z/2*exp t*exp (-(z*cosh t)) := by
  have him : (fun t : ℝ => z/2*exp t) '' univ = Ioi 0 := by
    ext u
    simp only [image_univ, mem_range, mem_Ioi]
    constructor
    · rintro ⟨t, rfl⟩; positivity
    · intro hu
      refine ⟨log (2*u/z), ?_⟩
      rw [exp_log (by positivity)]
      field_simp
  rw [← him, integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
    (fun t _ => ((hasDerivAt_exp t).const_mul (z/2)).hasDerivWithinAt), setIntegral_univ]
  · congr 1
    ext t
    rw [abs_of_pos (by positivity), smul_eq_mul]
    congr 2
    rw [cosh_eq, exp_neg]
    field_simp
    ring
  · intro a _ b _ hab
    have : exp a = exp b := mul_left_cancel₀ (by positivity) hab
    exact exp_injective this

lemma right_integral {z : ℝ} (hz : 0 < z) :
    (∫ u in Ioi z, exp (-u)*sqrt (u^2-z^2)) =
      ∫ t in Ioi (0:ℝ), z^2*sinh t^2*exp (-(z*cosh t)) := by
  have him : (fun t : ℝ => z*cosh t) '' Ioi 0 = Ioi z := by
    ext u
    simp only [mem_image, mem_Ioi]
    constructor
    · rintro ⟨t, ht, rfl⟩
      have := one_lt_cosh.mpr ht.ne'
      nlinarith
    · intro hu
      have h1 : 1 < u/z := (one_lt_div hz).mpr hu
      refine ⟨arcosh (u/z), arcosh_pos h1, ?_⟩
      rw [cosh_arcosh h1.le]
      field_simp
  rw [← him, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    (fun t _ => ((hasDerivAt_cosh t).const_mul z).hasDerivWithinAt)]
  · apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    have hs : 0 < sinh t := sinh_pos_iff.mpr ht
    have he : (z*cosh t)^2-z^2 = (z*sinh t)^2 := by
      rw [mul_pow, mul_pow, cosh_sq]; ring
    dsimp only
    rw [he, sqrt_sq (by positivity), abs_of_pos (by positivity), smul_eq_mul]
    ring
  · intro a ha b hb hab
    have h1 : cosh a = cosh b := mul_left_cancel₀ hz.ne' hab
    exact cosh_strictMonoOn.injOn (mem_Ici.mpr (le_of_lt ha)) (mem_Ici.mpr (le_of_lt hb)) h1

/-- The identity used after (3.7). -/
theorem laplace_identity {z : ℝ} (hz : 0 < z) :
    (∫ u in Ioi z, exp (-u)*sqrt (u^2-z^2)) = ∫ u in Ioi (0:ℝ), exp (-u-z^2/4/u) := by
  rw [left_integral hz, hyperbolic_identity hz, right_integral hz]
  have h := integral_comp_abs (f := fun t => z^2/2*sinh t^2*exp (-(z*cosh t)))
  simp only [cosh_abs, ← abs_sinh, sq_abs] at h
  rw [h, ← integral_const_mul]
  congr 1
  ext t
  ring

lemma exponential_eq : exponentialLaw =
    (volume.restrict (Ioi 0)).withDensity (fun u => ENNReal.ofReal (exp (-u))) := by
  unfold exponentialLaw
  rw [← withDensity_indicator measurableSet_Ioi]
  congr 1
  ext u
  by_cases hu : 0 < u <;> simp [indicator, hu]

instance exponential_probability : IsProbabilityMeasure exponentialLaw := by
  constructor
  rw [exponential_eq, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_neg_Ioi 0)
      (Eventually.of_forall fun u => (exp_pos _).le), integral_exp_neg_Ioi_zero,
    ENNReal.ofReal_one]

/-- The pushforward of the unit exponential law under `u ↦ s²/u`. -/
theorem exponential_map {s : ℝ} (hs : 0 < s) :
    exponentialLaw.map (fun u : ℝ => s^2/u) = inverseExponentialLaw s := by
  have hm : Measurable (fun u : ℝ => s^2/u) := by fun_prop
  ext B hB
  rw [Measure.map_apply hm hB, exponential_eq, withDensity_apply _ (hm hB),
    Measure.restrict_restrict (hm hB)]
  have him : (fun u : ℝ => s^2/u) '' (B ∩ Ioi 0) = (fun u : ℝ => s^2/u) ⁻¹' B ∩ Ioi 0 := by
    ext u
    simp only [mem_image, mem_inter_iff, mem_preimage, mem_Ioi]
    constructor
    · rintro ⟨y, ⟨h1, h2⟩, rfl⟩
      have : s^2/(s^2/y) = y := by field_simp
      exact ⟨by rwa [this], by positivity⟩
    · rintro ⟨h1, h2⟩
      exact ⟨s^2/u, ⟨h1, by positivity⟩, by field_simp⟩
  rw [← him, lintegral_image_eq_lintegral_abs_deriv_mul (hB.inter measurableSet_Ioi)
    (f' := fun y => -(s^2)/y^2)]
  · unfold inverseExponentialLaw
    rw [withDensity_apply _ hB, inter_comm, ← Measure.restrict_restrict measurableSet_Ioi,
      ← lintegral_indicator measurableSet_Ioi]
    congr 1
    ext y
    by_cases hy : 0 < y
    · rw [indicator_of_mem (mem_Ioi.mpr hy), ← ENNReal.ofReal_mul (abs_nonneg _), d, ite_eq_left hy]
      congr 1
      rw [neg_div, abs_neg, abs_of_pos (by positivity), neg_div]
    · rw [indicator_of_notMem (by simpa using hy), d, ite_eq_right hy, ENNReal.ofReal_zero]
  · intro y hy
    have hy0 : y ≠ 0 := ne_of_gt hy.2
    have h := ((hasDerivAt_inv hy0).const_mul (s^2)).hasDerivWithinAt (s := B ∩ Ioi 0)
    simp only [← div_eq_mul_inv] at h
    refine h.congr_deriv ?_
    rw [neg_div, mul_neg, div_eq_mul_inv]
  · intro a ha b hb hab
    have ha0 : a ≠ 0 := ne_of_gt ha.2
    have hb0 : b ≠ 0 := ne_of_gt hb.2
    have hs0 : s^2 ≠ 0 := by positivity
    dsimp only at hab
    field_simp at hab
    exact hab.symm

theorem inverse_probability {s : ℝ} (hs : 0 < s) :
    IsProbabilityMeasure (inverseExponentialLaw s) := by
  rw [← exponential_map hs]
  exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance

lemma d_measurable (s : ℝ) : Measurable (d s) := by
  unfold d
  exact Measurable.ite measurableSet_Ioi (by fun_prop) measurable_const

theorem inverse_positive {s : ℝ} : ∀ᵐ y ∂inverseExponentialLaw s, 0 < y := by
  unfold inverseExponentialLaw
  rw [ae_withDensity_iff (d_measurable s).ennreal_ofReal]
  refine Eventually.of_forall fun y hy => ?_
  by_contra h
  exact hy (by rw [d, ite_eq_right h, ENNReal.ofReal_zero])

theorem inverse_laplace {s lam : ℝ} (hs : 0 < s) (hl : 0 < lam) :
    (∫ y, exp (-(lam*y)) ∂inverseExponentialLaw s) =
      ∫ u in Ioi (2*s*sqrt lam), exp (-u)*sqrt (u^2-(2*s*sqrt lam)^2) := by
  rw [laplace_identity (by positivity), ← exponential_map hs,
    integral_map (by fun_prop) (by fun_prop), exponential_eq,
    integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (Eventually.of_forall fun u => ENNReal.ofReal_lt_top)]
  congr 1
  ext u
  rw [ENNReal.toReal_ofReal (exp_pos _).le, smul_eq_mul, ← exp_add]
  congr 1
  rw [mul_pow, mul_pow, sq_sqrt hl.le]
  ring

end CriticalFK.P81
