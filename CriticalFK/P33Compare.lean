import CriticalFK.P33Words
import CriticalFK.F05CauchyKernel
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! The masses differ from the Cauchy densities by at most the L¹ gap of the
characteristic functions, uniformly over all lattice points. -/
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal BigOperators Classical
namespace CriticalFK.P33

variable {w : ℤ → ℝ}

lemma mtorus : MeasurableSet torus := measurableSet_Icc
lemma ctorus : IsCompact torus := isCompact_Icc

lemma target_transform {t : ℝ} (ht : 0 < t) (x : ℝ) :
    (2 * Real.pi : ℂ)⁻¹ * ∫ u : ℝ, target t u * ph (-(u * x)) =
      (F05.cauchyDensity (Real.pi * t / 2) x : ℂ) := by
  rw [← F05.inverseFourier_cauchy _ (by positivity) x]
  unfold F05.inverseFourier
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  simp only [target, ph, F05.phase]
  rw [mul_comm]; push_cast; ring_nf

lemma integrable_target {t : ℝ} (ht : 0 < t) : Integrable (target t) :=
  F05.integrable_cauchy_characteristic _ (by positivity)

lemma pair_transform {t : ℝ} (ht : 0 < t) (x : ℝ × ℝ) :
    (2 * Real.pi : ℂ)⁻¹ ^ 2 * ∫ u : ℝ × ℝ, target t u.1 * target t u.2 *
        ph (-(u.1 * x.1 + u.2 * x.2)) = (S12.cauchyPairDensity t x : ℂ) := by
  have : (fun u : ℝ × ℝ => target t u.1 * target t u.2 * ph (-(u.1 * x.1 + u.2 * x.2))) =
      fun u : ℝ × ℝ => (target t u.1 * ph (-(u.1 * x.1))) * (target t u.2 * ph (-(u.2 * x.2))) := by
    funext u; rw [neg_add, ph_add]; ring
  rw [this, Measure.volume_eq_prod, integral_prod_mul (fun u : ℝ => target t u * ph (-(u * x.1)))
    (fun u : ℝ => target t u * ph (-(u * x.2)))]
  unfold S12.cauchyPairDensity
  push_cast
  rw [← target_transform ht, ← target_transform ht]; ring

lemma LogTail.mass_transform (h : LogTail w) {P : ℝ} (hP : 0 < P) (n : ℕ) (z : S12.IntegerEndpoint) :
    ((P ^ 2 * endMass w n z : ℝ) : ℂ) = (2 * Real.pi : ℂ)⁻¹ ^ 2 * ∫ u : ℝ × ℝ, box2 w P n u *
      ph (-(u.1 * (S12.scaledEndpoint P z).1 + u.2 * (S12.scaledEndpoint P z).2)) := by
  have := h.isProbabilityMeasure_word n
  have h1 := inversion_two (wordLaw w n) (S := S12.integerEndpoint) (measurable_of_countable _) z
  simp_rw [h.char_word] at h1
  let H : ℝ × ℝ → ℂ := (torus ×ˢ torus).indicator (fun θ : ℝ × ℝ =>
    (symb w θ.1 + symb w θ.2) ^ n * ph (-(θ.1 * z.1 + θ.2 * z.2)))
  have h2 := Measure.integral_comp_inv_smul (volume : Measure (ℝ × ℝ)) H P
  have h3 : (fun u : ℝ × ℝ => H (P⁻¹ • u)) = fun u => box2 w P n u *
      ph (-(u.1 * (S12.scaledEndpoint P z).1 + u.2 * (S12.scaledEndpoint P z).2)) := by
    funext u
    simp only [H, box2]
    by_cases hu : P⁻¹ • u ∈ torus ×ˢ torus
    · rw [indicator_of_mem hu, indicator_of_mem hu]
      congr 2
      simp only [S12.scaledEndpoint, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    · rw [indicator_of_notMem hu, indicator_of_notMem hu, zero_mul]
  rw [h3, integral_indicator (mtorus.prod mtorus)] at h2
  rw [h2]
  have hf : |P ^ Module.finrank ℝ (ℝ × ℝ)| = P ^ 2 := by simp [abs_of_pos hP]
  rw [hf, Complex.real_smul]
  push_cast
  rw [endMass, h1]
  push_cast; ring

lemma LogTail.signed_transform (h : LogTail w) {P : ℝ} (hP : 0 < P) (n : ℕ) (k : ℤ) :
    ((P * signedMass w n k : ℝ) : ℂ) = (2 * Real.pi : ℂ)⁻¹ * ∫ u : ℝ, box1 w P n u *
      ph (-(u * ((k : ℝ) / P))) := by
  have := h.isProbabilityMeasure_signed
  have h1 := inversion_one (Measure.pi (fun _ : Fin n => signedLaw w)) (S := fun v => ∑ i, v i)
    (measurable_of_countable _) k
  simp_rw [h.char_signed_word] at h1
  let H : ℝ → ℂ := torus.indicator (fun θ : ℝ => (2 * symb w θ) ^ n * ph (-(θ * k)))
  have h2 := Measure.integral_comp_inv_smul (volume : Measure ℝ) H P
  have h3 : (fun u : ℝ => H (P⁻¹ • u)) = fun u => box1 w P n u * ph (-(u * ((k : ℝ) / P))) := by
    funext u
    simp only [H, box1]
    by_cases hu : P⁻¹ • u ∈ torus
    · rw [indicator_of_mem hu, indicator_of_mem hu]
      congr 2
      simp only [smul_eq_mul]; ring
    · rw [indicator_of_notMem hu, indicator_of_notMem hu, zero_mul]
  rw [h3, integral_indicator mtorus] at h2
  rw [h2]
  have hf : |P ^ Module.finrank ℝ ℝ| = P := by simp [abs_of_pos hP]
  rw [hf, Complex.real_smul]
  push_cast
  rw [signedMass, h1]
  push_cast; ring

/-- `(2π)⁻¹ ≤ 1` is all that is used about the constant. -/
lemma inv_two_pi_le : ‖(2 * Real.pi : ℂ)⁻¹‖ ≤ 1 := by
  rw [norm_inv, norm_mul, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
  rw [Complex.norm_ofNat]
  exact inv_le_one_of_one_le₀ (by linarith [Real.two_le_pi])

lemma transform_diff {E : Type*} [MeasureSpace E] {c : ℂ} (hc : ‖c‖ ≤ 1) {f g : E → ℂ} {e : E → ℝ}
    (he : Measurable e) (hf : Integrable f) (hg : Integrable g) {a b : ℝ}
    (ha : (a : ℂ) = c * ∫ u, f u * ph (e u)) (hb : (b : ℂ) = c * ∫ u, g u * ph (e u)) :
    |a - b| ≤ ∫ u, ‖f u - g u‖ := by
  have hm : ∀ {k : E → ℂ}, Integrable k → Integrable (fun u => k u * ph (e u)) := fun hk =>
    hk.mul_bdd (c := 1) (continuous_ph.measurable.comp he).aestronglyMeasurable
      (Eventually.of_forall fun u => by simp)
  have h1 : ((a - b : ℝ) : ℂ) = c * ∫ u, (f u - g u) * ph (e u) := by
    push_cast
    rw [ha, hb, ← mul_sub, ← integral_sub (hm hf) (hm hg)]
    congr 2; funext u; ring
  rw [← Real.norm_eq_abs, ← Complex.norm_real, h1, norm_mul]
  calc _ ≤ 1 * ∫ u, ‖(f u - g u) * ph (e u)‖ :=
        mul_le_mul hc (norm_integral_le_integral_norm _) (norm_nonneg _) zero_le_one
    _ = _ := by simp

lemma LogTail.integrable_box2 (h : LogTail w) (hc : Continuous (symb w)) {P : ℝ} (hP : 0 < P) (n : ℕ) :
    Integrable (box2 w P n) := by
  have h1 : Integrable ((torus ×ˢ torus).indicator
      (fun θ : ℝ × ℝ => (symb w θ.1 + symb w θ.2) ^ n)) := by
    rw [integrable_indicator_iff (mtorus.prod mtorus)]
    exact (((hc.comp continuous_fst).add (hc.comp continuous_snd)).pow n).continuousOn.integrableOn_compact
      (ctorus.prod ctorus)
  exact h1.comp_smul (inv_ne_zero hP.ne')

lemma LogTail.integrable_box1 (h : LogTail w) (hc : Continuous (symb w)) {P : ℝ} (hP : 0 < P) (n : ℕ) :
    Integrable (box1 w P n) := by
  have h1 : Integrable (torus.indicator (fun θ : ℝ => (2 * symb w θ) ^ n)) := by
    rw [integrable_indicator_iff mtorus]
    exact ((continuous_const.mul hc).pow n).continuousOn.integrableOn_compact ctorus
  exact h1.comp_smul (inv_ne_zero hP.ne')

theorem LogTail.joint_le_gap (h : LogTail w) (hc : Continuous (symb w)) {P t : ℝ} (hP : 0 < P) (ht : 0 < t) (n : ℕ)
    (z : S12.IntegerEndpoint) :
    |P ^ 2 * endMass w n z - S12.cauchyPairDensity t (S12.scaledEndpoint P z)| ≤ gap2 w P n t := by
  refine transform_diff (c := (2 * Real.pi : ℂ)⁻¹ ^ 2)
    (e := fun u : ℝ × ℝ => -(u.1 * (S12.scaledEndpoint P z).1 + u.2 * (S12.scaledEndpoint P z).2))
    ?_ (by fun_prop) (h.integrable_box2 hc hP n) ?_ (h.mass_transform hP n z) (pair_transform ht _).symm
  · rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) inv_two_pi_le
  · exact (integrable_target ht).mul_prod (integrable_target ht)

theorem LogTail.scalar_le_gap (h : LogTail w) (hc : Continuous (symb w)) {P t : ℝ} (hP : 0 < P) (ht : 0 < t) (n : ℕ) (k : ℤ) :
    |P * signedMass w n k - F05.cauchyDensity (Real.pi * t) ((k : ℝ) / P)| ≤ gap1 w P n t := by
  have h2 := target_transform (t := 2 * t) (by positivity) ((k : ℝ) / P)
  rw [show Real.pi * (2 * t) / 2 = Real.pi * t by ring] at h2
  exact transform_diff inv_two_pi_le (e := fun u : ℝ => -(u * ((k : ℝ) / P))) (by fun_prop)
    (h.integrable_box1 hc hP n) (integrable_target (by positivity)) (h.signed_transform hP n k) h2.symm

end CriticalFK.P33
