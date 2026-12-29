import CriticalFK.S42Statements

/-! P453: the measure `dx/x` on `(0,∞)`, multiplicative convolution, and the Mellin transform `∫ x^z`. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace CriticalFK.P453

/-- `dx/x` on `(0,∞)`. -/
def mm : Measure ℝ := (volume.restrict (Ioi (0 : ℝ))).withDensity fun x => ENNReal.ofReal x⁻¹

instance : SigmaFinite mm := by unfold mm; exact SigmaFinite.withDensity_ofReal _

theorem lint_mm {F : ℝ → ℝ≥0∞} (hF : Measurable F) : ∫⁻ x, F x ∂mm = ∫⁻ x in Ioi 0, ENNReal.ofReal x⁻¹ * F x := by
  rw [mm, lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hF]; rfl

theorem ae_mm_iff {P : ℝ → Prop} : (∀ᵐ x ∂mm, P x) ↔ ∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)), P x := by
  rw [mm, ae_withDensity_iff (by fun_prop)]
  refine eventually_congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have : ENNReal.ofReal x⁻¹ ≠ 0 := by simpa using hx
  simp [this]

theorem ae_pos : ∀ᵐ x ∂mm, 0 < x := ae_mm_iff.2 (ae_restrict_mem measurableSet_Ioi)

theorem lint_Ioi_scale {t : ℝ} (ht : 0 < t) (F : ℝ → ℝ≥0∞) :
    ∫⁻ x in Ioi (0 : ℝ), F x = ENNReal.ofReal t * ∫⁻ x in Ioi (0 : ℝ), F (t * x) := by
  have him : (fun x => t * x) '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
    ext y; simp only [mem_image, mem_Ioi]
    exact ⟨fun ⟨x, hx, e⟩ => e ▸ mul_pos ht hx, fun hy => ⟨y / t, div_pos hy ht, by field_simp⟩⟩
  have h := lintegral_image_eq_lintegral_abs_deriv_mul (s := Ioi (0 : ℝ)) (f := fun x => t * x) (f' := fun _ => t) measurableSet_Ioi
    (fun x _ => by simpa using ((hasDerivAt_id x).const_mul t).hasDerivWithinAt)
    (fun a _ b _ h => mul_left_cancel₀ ht.ne' h) F
  rw [him, abs_of_pos ht, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at h
  exact h

theorem lint_scale {t : ℝ} (ht : 0 < t) {F : ℝ → ℝ≥0∞} (hF : Measurable F) : ∫⁻ x, F (t * x) ∂mm = ∫⁻ x, F x ∂mm := by
  rw [lint_mm hF, lint_mm (F := fun x => F (t * x)) (hF.comp (measurable_const_mul t)),
    lint_Ioi_scale ht (fun x => ENNReal.ofReal x⁻¹ * F x), ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
  have hx : 0 < x := hx
  rw [← mul_assoc, ← ENNReal.ofReal_mul ht.le]
  congr 2; field_simp

theorem lint_inv {F : ℝ → ℝ≥0∞} (hF : Measurable F) : ∫⁻ x, F x⁻¹ ∂mm = ∫⁻ x, F x ∂mm := by
  have him : (fun x : ℝ => x⁻¹) '' Ioi 0 = Ioi (0 : ℝ) := by
    ext y; simp only [mem_image, mem_Ioi]
    exact ⟨fun ⟨x, hx, e⟩ => e ▸ inv_pos.2 hx, fun hy => ⟨y⁻¹, inv_pos.2 hy, inv_inv y⟩⟩
  have h := lintegral_image_eq_lintegral_abs_deriv_mul (s := Ioi (0 : ℝ)) (f := fun x : ℝ => x⁻¹) (f' := fun x => -(x ^ 2)⁻¹) measurableSet_Ioi
    (fun x hx => (hasDerivAt_inv (ne_of_gt hx)).hasDerivWithinAt)
    (fun a _ b _ h => inv_injective h) (fun x => ENNReal.ofReal x⁻¹ * F x)
  rw [him] at h
  rw [lint_mm hF, lint_mm (F := fun x => F x⁻¹) (hF.comp measurable_inv), h]
  refine setLIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
  have hx : 0 < x := hx
  rw [← mul_assoc, ← ENNReal.ofReal_mul (abs_nonneg _), abs_neg, abs_of_pos (by positivity)]
  congr 2; field_simp

/-- Multiplicative convolution. -/
def cv (φ ψ : ℝ → ℝ≥0∞) (x : ℝ) : ℝ≥0∞ := ∫⁻ y, φ (x / y) * ψ y ∂mm

variable {φ ψ : ℝ → ℝ≥0∞}

theorem cv_meas (hφ : Measurable φ) (hψ : Measurable ψ) : Measurable (cv φ ψ) := by
  have : Measurable fun p : ℝ × ℝ => φ (p.1 / p.2) * ψ p.2 := by fun_prop
  exact this.lintegral_prod_right'

theorem cv_measure (hφ : Measurable φ) (hψ : Measurable ψ) :
    mm.withDensity (cv φ ψ) = ((mm.withDensity φ).prod (mm.withDensity ψ)).map fun p => p.1 * p.2 := by
  refine Measure.ext_of_lintegral _ fun F hF => ?_
  rw [lintegral_map hF (by fun_prop), lintegral_prod_symm' _ (by fun_prop),
    lintegral_withDensity_eq_lintegral_mul _ (cv_meas hφ hψ) hF]
  have h1 : ∀ x, (cv φ ψ * F) x = ∫⁻ y, φ (x / y) * ψ y * F x ∂mm := fun x =>
    (lintegral_mul_const _ (by fun_prop)).symm
  simp_rw [h1]
  rw [lintegral_lintegral_swap (by fun_prop), lintegral_withDensity_eq_lintegral_mul _ hψ
    (Measurable.lintegral_prod_left' (f := fun p : ℝ × ℝ => F (p.1 * p.2)) (by fun_prop))]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_pos] with y hy
  rw [Pi.mul_apply, lintegral_withDensity_eq_lintegral_mul _ hφ (by fun_prop), ← lintegral_const_mul _ (by fun_prop),
    ← lint_scale hy (F := fun x => φ (x / y) * ψ y * F x) (by fun_prop)]
  refine lintegral_congr fun x => ?_
  rw [mul_div_cancel_left₀ _ hy.ne', Pi.mul_apply, mul_comm y x]
  ring

theorem cv_moment (hφ : Measurable φ) (hψ : Measurable ψ) (a : ℝ) :
    ∫⁻ x, ENNReal.ofReal (x ^ a) * cv φ ψ x ∂mm = (∫⁻ x, ENNReal.ofReal (x ^ a) * φ x ∂mm) * ∫⁻ x, ENNReal.ofReal (x ^ a) * ψ x ∂mm := by
  have hF : Measurable fun x : ℝ => ENNReal.ofReal (x ^ a) := by fun_prop
  have w : ∀ {u : ℝ → ℝ≥0∞}, Measurable u → ∫⁻ x, ENNReal.ofReal (x ^ a) * u x ∂mm = ∫⁻ x, ENNReal.ofReal (x ^ a) ∂mm.withDensity u :=
    fun hu => by rw [lintegral_withDensity_eq_lintegral_mul _ hu hF]; exact lintegral_congr fun x => mul_comm _ _
  rw [w (cv_meas hφ hψ), w hφ, w hψ, cv_measure hφ hψ, lintegral_map hF (by fun_prop),
    ← lintegral_prod_mul hF.aemeasurable hF.aemeasurable]
  refine lintegral_congr_ae ?_
  have h1 : ∀ᵐ p ∂(mm.withDensity φ).prod (mm.withDensity ψ), 0 < p.1 :=
    Measure.quasiMeasurePreserving_fst.ae ((withDensity_absolutelyContinuous _ _).ae_le ae_pos)
  have h2 : ∀ᵐ p ∂(mm.withDensity φ).prod (mm.withDensity ψ), 0 < p.2 :=
    Measure.quasiMeasurePreserving_snd.ae ((withDensity_absolutelyContinuous _ _).ae_le ae_pos)
  filter_upwards [h1, h2] with p h1 h2
  rw [Real.mul_rpow h1.le h2.le, ENNReal.ofReal_mul (Real.rpow_nonneg h1.le _)]

/-- `∫ x^z dμ`. -/
def mel (μ : Measure ℝ) (z : ℂ) : ℂ := ∫ x, (x : ℂ) ^ z ∂μ

theorem meas_cpow (z : ℂ) : Measurable fun x : ℝ => (x : ℂ) ^ z := by fun_prop

theorem ae_pos_wd (φ : ℝ → ℝ≥0∞) : ∀ᵐ x ∂mm.withDensity φ, 0 < x := (withDensity_absolutelyContinuous _ _).ae_le ae_pos

theorem mel_cv (hφ : Measurable φ) (hψ : Measurable ψ) (z : ℂ) :
    mel (mm.withDensity (cv φ ψ)) z = mel (mm.withDensity φ) z * mel (mm.withDensity ψ) z := by
  rw [mel, cv_measure hφ hψ, integral_map (by fun_prop) (meas_cpow z).aestronglyMeasurable, mel, mel, ← integral_prod_mul]
  refine integral_congr_ae ?_
  have h1 : ∀ᵐ p ∂(mm.withDensity φ).prod (mm.withDensity ψ), 0 < p.1 := Measure.quasiMeasurePreserving_fst.ae (ae_pos_wd φ)
  have h2 : ∀ᵐ p ∂(mm.withDensity φ).prod (mm.withDensity ψ), 0 < p.2 := Measure.quasiMeasurePreserving_snd.ae (ae_pos_wd ψ)
  filter_upwards [h1, h2] with p a b
  simp only [Complex.ofReal_mul]
  exact Complex.mul_cpow_ofReal_nonneg a.le b.le z

theorem mel_rpow (hφ : Measurable φ) (a : ℝ) (z : ℂ) :
    mel (mm.withDensity fun x => ENNReal.ofReal (x ^ a) * φ x) z = mel (mm.withDensity φ) (z + a) := by
  have h : mm.withDensity (fun x => ENNReal.ofReal (x ^ a) * φ x) =
      (mm.withDensity φ).withDensity fun x => ENNReal.ofReal (x ^ a) := by
    rw [← withDensity_mul _ hφ (by fun_prop)]
    congr 1; funext x; exact mul_comm _ _
  rw [mel, h, integral_withDensity_eq_integral_toReal_smul (by fun_prop) (.of_forall fun _ => ENNReal.ofReal_lt_top), mel]
  refine integral_congr_ae ?_
  filter_upwards [ae_pos_wd φ] with x hx
  rw [ENNReal.toReal_ofReal (Real.rpow_nonneg hx.le _), Complex.cpow_add _ _ (by exact_mod_cast hx.ne'),
    Complex.real_smul, Complex.ofReal_cpow hx.le, mul_comm]

theorem mel_inv (hφ : Measurable φ) (z : ℂ) : mel (mm.withDensity fun x => φ x⁻¹) z = mel (mm.withDensity φ) (-z) := by
  have h : mm.withDensity (fun x => φ x⁻¹) = (mm.withDensity φ).map fun x => x⁻¹ := by
    refine Measure.ext_of_lintegral _ fun F hF => ?_
    rw [lintegral_map hF measurable_inv, lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hF,
      lintegral_withDensity_eq_lintegral_mul _ hφ (by fun_prop), ← lint_inv (by fun_prop)]
    simp
  rw [mel, h, integral_map (by fun_prop) (meas_cpow z).aestronglyMeasurable, mel]
  refine integral_congr_ae ?_
  filter_upwards [ae_pos_wd φ] with x hx
  rw [Complex.cpow_neg, Complex.ofReal_inv, Complex.inv_cpow _ _ (by rw [Complex.arg_ofReal_of_nonneg hx.le]; exact Real.pi_pos.ne)]

theorem mel_const (hφ : Measurable φ) (c : ℝ≥0∞) (z : ℂ) :
    mel (mm.withDensity fun x => c * φ x) z = c.toReal * mel (mm.withDensity φ) z := by
  have h : mm.withDensity (fun x => c * φ x) = c • mm.withDensity φ := withDensity_smul c hφ
  rw [mel, h, integral_smul_measure, mel, Complex.real_smul]

theorem mel_congr (h : φ =ᵐ[mm] ψ) (z : ℂ) : mel (mm.withDensity φ) z = mel (mm.withDensity ψ) z := by
  rw [withDensity_congr_ae h]

/-! ### The transform of `(1+x)^{-2}` -/

def ex (x : ℝ) : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-x))
def kap (x : ℝ) : ℝ≥0∞ := ENNReal.ofReal ((1 + x) ^ (-2 : ℝ))

theorem ex_meas : Measurable ex := by unfold ex; fun_prop
theorem kap_meas : Measurable kap := by unfold kap; fun_prop

theorem mel_ex {z : ℂ} (hz : 0 < z.re) : mel (mm.withDensity ex) z = Complex.Gamma z := by
  rw [Complex.Gamma_eq_integral hz, Complex.GammaIntegral, mel, mm, ← withDensity_mul _ (by fun_prop) ex_meas,
    integral_withDensity_eq_integral_toReal_smul ((by fun_prop : Measurable fun x : ℝ => ENNReal.ofReal x⁻¹).mul ex_meas)
      (.of_forall fun _ => ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)]
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
  have hx : 0 < x := hx
  have hx' : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  simp only [Pi.mul_apply, ex, ENNReal.toReal_mul, ENNReal.toReal_ofReal (inv_pos.2 hx).le,
    ENNReal.toReal_ofReal (Real.exp_pos _).le, Complex.real_smul, Complex.cpow_sub _ _ hx', Complex.cpow_one]
  push_cast; field_simp

theorem gamma_lint {r : ℝ} (hr : 0 < r) : ∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal (y * Real.exp (-(r * y))) = ENNReal.ofReal (r ^ (-2 : ℝ)) := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 2) (r := r) (by norm_num) hr
  have h2 : Real.Gamma 2 = 1 := by
    simp
  have e : (1 / r) ^ (2 : ℝ) * Real.Gamma 2 = r ^ (-2 : ℝ) := by
    rw [h2, mul_one, one_div, Real.inv_rpow hr.le, Real.rpow_neg hr.le]
  have e2 : ∀ t : ℝ, t ^ ((2 : ℝ) - 1) * Real.exp (-(r * t)) = t * Real.exp (-(r * t)) := fun t => by norm_num
  simp_rw [e2] at h
  rw [e] at h
  rw [← h, ofReal_integral_eq_lintegral_ofReal]
  · by_contra hn
    rw [integral_undef hn] at h
    exact (Real.rpow_pos_of_pos hr (-2)).ne h
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    exact mul_nonneg (le_of_lt hy) (Real.exp_pos _).le

theorem kap_eq : kap =ᵐ[mm] cv ex fun y => ENNReal.ofReal (y ^ (-2 : ℝ)) * ex y⁻¹ := by
  filter_upwards [ae_pos] with x hx
  have hm : Measurable fun y : ℝ => ex (x * y) * (ENNReal.ofReal (y ^ (2 : ℝ)) * ex y) := by
    unfold ex; fun_prop
  have h1 : cv ex (fun y => ENNReal.ofReal (y ^ (-2 : ℝ)) * ex y⁻¹) x =
      ∫⁻ y, ex (x * y) * (ENNReal.ofReal (y ^ (2 : ℝ)) * ex y) ∂mm := by
    rw [← lint_inv hm]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_pos] with y hy
    rw [div_eq_mul_inv, Real.inv_rpow hy.le, Real.rpow_neg hy.le]
  rw [h1, lint_mm hm, kap, ← gamma_lint (by linarith : 0 < 1 + x)]
  refine setLIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
  have hy : 0 < y := hy
  simp only [ex]
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [show -((1 + x) * y) = -(x * y) + -y by ring, Real.exp_add, Real.rpow_two]
  field_simp

/-- `∫ x^z (1+x)^{-2} dx/x = Γ(z) Γ(2-z)`. -/
theorem mel_kap {z : ℂ} (h0 : 0 < z.re) (h2 : z.re < 2) : mel (mm.withDensity kap) z = Complex.Gamma z * Complex.Gamma (2 - z) := by
  have he : Measurable fun y : ℝ => ex y⁻¹ := ex_meas.comp measurable_inv
  rw [mel_congr kap_eq, mel_cv (ψ := fun y => ENNReal.ofReal (y ^ (-2 : ℝ)) * ex y⁻¹) ex_meas
      ((by fun_prop : Measurable fun y : ℝ => ENNReal.ofReal (y ^ (-2 : ℝ))).mul he),
    mel_ex h0, mel_rpow he, mel_inv ex_meas, mel_ex (by simp; linarith)]
  congr 2; push_cast; ring

end CriticalFK.P453
