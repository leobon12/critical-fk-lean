import CriticalFK.P158Phi

/-! The kernels `q t h = (t/π) gk 1 (h^2 + t^2)` (relativistic Cauchy densities) form a
convolution semigroup. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal
namespace CriticalFK.P158

def qb (b t h : ℝ) : ℝ := t / Real.pi * gk b (h ^ 2 + t ^ 2)

abbrev q (t h : ℝ) : ℝ := qb 1 t h

lemma sq_pos {t : ℝ} (ht : 0 < t) (h : ℝ) : 0 < h ^ 2 + t ^ 2 := by positivity

/-- The two variable integrand. -/
def ig (b t u : ℝ) (p : ℝ × ℝ) : ℂ :=
  (Real.exp (-(p.1 * (p.2 ^ 2 + t ^ 2)) - b / p.1) : ℂ) * Complex.exp ((u * p.2 : ℝ) * Complex.I)

lemma meas_ig (b t u : ℝ) : Measurable (ig b t u) := by unfold ig; fun_prop

lemma norm_ig (b t u : ℝ) (p : ℝ × ℝ) :
    ‖ig b t u p‖ = Real.exp (-(p.1 * (p.2 ^ 2 + t ^ 2)) - b / p.1) := by
  rw [ig, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le]

lemma split_exp (b t v h : ℝ) : Real.exp (-(v * (h ^ 2 + t ^ 2)) - b / v) =
    Real.exp (-(v * t ^ 2) - b / v) * Real.exp (-v * h ^ 2) := by rw [← Real.exp_add]; ring_nf

lemma int_ig {b t : ℝ} (hb : 0 ≤ b) (ht : 0 < t) (u : ℝ) :
    Integrable (ig b t u) ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
  rw [integrable_prod_iff (meas_ig b t u).aestronglyMeasurable]
  constructor
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    have h1 := (integrable_exp_neg_mul_sq (show (0:ℝ) < v from hv)).const_mul
      (Real.exp (-(v * t ^ 2) - b / v))
    refine h1.mono' ((meas_ig b t u).comp measurable_prodMk_left).aestronglyMeasurable
      (.of_forall fun h => ?_)
    rw [norm_ig, split_exp]
  · have h2 : IntegrableOn (fun v : ℝ => Real.sqrt Real.pi * (v ^ ((1/2 : ℝ) - 1) * Real.exp (-(t^2 * v))))
        (Ioi 0) := by
      have := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := (1/2:ℝ) - 1) (b := t ^ 2)
        (by norm_num) (by norm_num) (by positivity)
      refine (this.congr_fun (fun v _ => ?_) measurableSet_Ioi).const_mul _
      simp only [Real.rpow_one]; ring_nf
    refine h2.mono' ?_ ?_
    · exact ((meas_ig b t u).norm.stronglyMeasurable.integral_prod_right').aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
      have hv0 : (0:ℝ) < v := hv
      simp only [norm_ig, split_exp]
      rw [integral_const_mul, integral_gaussian, Real.norm_of_nonneg (by positivity),
        Real.sqrt_div Real.pi_pos.le, show (1/2:ℝ) - 1 = -(1/2) by norm_num, Real.rpow_neg hv0.le,
        ← Real.sqrt_eq_rpow]
      have : Real.exp (-(v * t ^ 2) - b / v) ≤ Real.exp (-(t ^ 2 * v)) :=
        Real.exp_le_exp.2 (by have := div_nonneg hb hv0.le; linarith [mul_comm v (t ^ 2)])
      calc _ ≤ Real.exp (-(t ^ 2 * v)) * (Real.sqrt Real.pi * (Real.sqrt v)⁻¹) :=
            mul_le_mul this (div_eq_mul_inv _ _).le (by positivity) (Real.exp_pos _).le
        _ = _ := by ring

/-- The transform in the mixing variable. -/
def La (t c : ℝ) : ℂ := (t / Real.pi : ℝ) * ∫ v in Ioi (0 : ℝ),
  ((Real.exp (-(v * t ^ 2) - c / v) : ℝ) : ℂ) * (Real.pi / v : ℂ) ^ (1 / 2 : ℂ)

lemma qb_swap {b t : ℝ} (hb : 0 ≤ b) (ht : 0 < t) (u : ℝ) :
    Integrable (fun h : ℝ => (qb b t h : ℂ) * Complex.exp ((u * h : ℝ) * Complex.I)) ∧
    ∫ h : ℝ, (qb b t h : ℂ) * Complex.exp ((u * h : ℝ) * Complex.I) = La t (u ^ 2 / 4 + b) := by
  have hi := int_ig hb ht u
  have e : (fun h : ℝ => (qb b t h : ℂ) * Complex.exp ((u * h : ℝ) * Complex.I)) =
      fun h => ((t / Real.pi : ℝ) : ℂ) * ∫ v in Ioi (0 : ℝ), ig b t u (v, h) := by
    funext h
    simp only [ig, qb, gk]
    rw [integral_mul_const, integral_complex_ofReal]
    push_cast; ring
  constructor
  · rw [e]; exact hi.integral_prod_right.const_mul _
  · rw [e, integral_const_mul, La]
    congr 1
    rw [integral_integral_swap (f := fun h v => ig b t u (v, h)) hi.swap]
    refine setIntegral_congr_fun measurableSet_Ioi fun v hv => ?_
    have hv0 : (0:ℝ) < v := hv
    have h1 := fourierIntegral_gaussian (b := (v : ℂ)) (by simpa using hv0) (u : ℂ)
    have e2 : ∀ h : ℝ, ig b t u (v, h) = ((Real.exp (-(v * t ^ 2) - b / v) : ℝ) : ℂ) *
        (Complex.exp (Complex.I * u * h) * Complex.exp (-(v : ℂ) * h ^ 2)) := by
      intro h
      simp only [ig]
      push_cast
      simp only [← Complex.exp_add]; ring_nf
    simp only [e2]
    rw [integral_const_mul, h1]
    push_cast
    rw [mul_comm ((Real.pi / v : ℂ) ^ (1/2:ℂ)), ← mul_assoc, ← Complex.exp_add]
    congr 2
    have : (v : ℂ) ≠ 0 := by exact_mod_cast hv0.ne'
    field_simp; ring

/-- Value of the transform, from the Cauchy case. -/
lemma La_eq {t : ℝ} (ht : 0 < t) {c : ℝ} (hc : 0 ≤ c) :
    La t c = Complex.exp (-((t * (2 * Real.sqrt c) : ℝ) : ℂ)) := by
  have h := (qb_swap le_rfl ht (2 * Real.sqrt c)).2
  have e1 : (2 * Real.sqrt c) ^ 2 / 4 + 0 = c := by rw [mul_pow, Real.sq_sqrt hc]; ring
  rw [e1] at h
  rw [← h]
  obtain ⟨γ, rfl⟩ : ∃ γ : ℝ≥0, (γ : ℝ) = t := ⟨⟨t, ht.le⟩, rfl⟩
  have hγ : γ ≠ 0 := fun h => ht.ne' (congrArg NNReal.toReal h)
  have hc := F04.cauchy_characteristic γ (2 * Real.sqrt c)
  rw [charFun_apply_real, cauchyMeasure_of_scale_ne_zero 0 hγ,
    integral_withDensity_eq_integral_toReal_smul (measurable_cauchyPDF 0 _)
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
    abs_of_nonneg (by positivity : 0 ≤ 2 * Real.sqrt c)] at hc
  rw [← hc]
  refine integral_congr_ae (.of_forall fun h => ?_)
  have h0 : 0 < h ^ 2 + (γ : ℝ) ^ 2 := sq_pos ht h
  have e2 : (cauchyPDF 0 γ h).toReal = qb 0 γ h := by
    rw [cauchyPDF, ENNReal.toReal_ofReal (by unfold cauchyPDFReal; positivity), qb, gk_zero h0]
    unfold cauchyPDFReal
    simp only [sub_zero]
    field_simp
  simp only [e2, Complex.real_smul]
  push_cast; rfl

lemma q_char {t : ℝ} (ht : 0 < t) (u : ℝ) :
    ∫ h : ℝ, (q t h : ℂ) * Complex.exp ((u * h : ℝ) * Complex.I) =
      Complex.exp (-((t * (2 * Real.sqrt (u ^ 2 / 4 + 1)) : ℝ) : ℂ)) := by
  rw [(qb_swap zero_le_one ht u).2, La_eq ht (by positivity)]

/-! ### Elementary properties -/

lemma q_pos {t : ℝ} (ht : 0 < t) (h : ℝ) : 0 < q t h :=
  mul_pos (div_pos ht Real.pi_pos) (gk_pos (sq_pos ht h))

lemma q_neg (t h : ℝ) : q t (-h) = q t h := by simp [qb]

lemma q_cont {t : ℝ} (ht : 0 < t) : Continuous (q t) := by
  have : Continuous fun h : ℝ => gk 1 (h ^ 2 + t ^ 2) :=
    gk_cont.comp_continuous (by fun_prop) fun h => sq_pos ht h
  exact this.const_mul _

lemma q_le {t : ℝ} (ht : 0 < t) (h : ℝ) : q t h ≤ 1 / (Real.pi * t) := by
  have h1 := gk_le (sq_pos ht h)
  have h2 : 1 / (h ^ 2 + t ^ 2) ≤ 1 / t ^ 2 := by gcongr; nlinarith [sq_nonneg h]
  calc q t h ≤ t / Real.pi * (1 / t ^ 2) := by
        unfold q qb; gcongr; exact h1.trans h2
    _ = _ := by field_simp

lemma q_int {t : ℝ} (ht : 0 < t) : Integrable (q t) := by
  have h := (qb_swap zero_le_one ht 0).1
  simp only [zero_mul, Complex.ofReal_zero, Complex.exp_zero, mul_one] at h
  exact h.re

/-- Larger time, up to the factor. -/
lemma q_mono {s t : ℝ} (hs : 0 < s) (h : s ≤ t) (a : ℝ) : s / t * q t a ≤ q s a := by
  have ht := hs.trans_le h
  have h1 : gk 1 (a ^ 2 + t ^ 2) ≤ gk 1 (a ^ 2 + s ^ 2) := gk_anti (sq_pos hs a) (by gcongr)
  calc s / t * q t a = s / Real.pi * gk 1 (a ^ 2 + t ^ 2) := by unfold q qb; field_simp
    _ ≤ _ := by unfold q qb; gcongr

/-! ### The semigroup -/

def nu (t : ℝ) : Measure ℝ := volume.withDensity fun h => ENNReal.ofReal (q t h)

lemma nu_fin {t : ℝ} (ht : 0 < t) : IsFiniteMeasure (nu t) :=
  isFiniteMeasure_withDensity_ofReal (q_int ht).2

lemma nu_char {t : ℝ} (ht : 0 < t) (u : ℝ) : charFun (nu t) u =
    Complex.exp (-((t * (2 * Real.sqrt (u ^ 2 / 4 + 1)) : ℝ) : ℂ)) := by
  rw [charFun_apply_real, nu, integral_withDensity_eq_integral_toReal_smul
    (q_cont ht).measurable.ennreal_ofReal (.of_forall fun _ => ENNReal.ofReal_lt_top), ← q_char ht]
  refine integral_congr_ae (.of_forall fun h => ?_)
  simp only [ENNReal.toReal_ofReal (q_pos ht h).le, Complex.real_smul]
  push_cast; rfl

lemma nu_conv {s t : ℝ} (hs : 0 < s) (ht : 0 < t) : (nu s).conv (nu t) = nu (s + t) := by
  have := nu_fin hs; have := nu_fin ht; have := nu_fin (add_pos hs ht)
  refine Measure.ext_of_charFun (funext fun u => ?_)
  rw [charFun_conv, nu_char hs, nu_char ht, nu_char (add_pos hs ht), ← Complex.exp_add]
  congr 1; push_cast; ring

lemma q_prod_int {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (a : ℝ) :
    Integrable (fun h => q s h * q t (a - h)) :=
  (q_int hs).mul_bdd (c := 1 / (Real.pi * t)) ((q_cont ht).comp (by fun_prop)).aestronglyMeasurable
    (.of_forall fun h => by rw [Real.norm_of_nonneg (q_pos ht _).le]; exact q_le ht _)

/-- **The semigroup law of the kernels.** -/
theorem q_semi {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (a : ℝ) :
    ∫ h, q s h * q t (a - h) = q (s + t) a := by
  have := nu_fin hs; have := nu_fin ht
  have hst := add_pos hs ht
  set F : ℝ → ℝ := fun a => ∫ h, q s h * q t (a - h) with hF
  have hc : Continuous F := by
    refine continuous_of_dominated (bound := fun h => q s h * (1 / (Real.pi * t)))
      (fun a => (q_prod_int hs ht a).aestronglyMeasurable) (fun a => .of_forall fun h => ?_)
      ((q_int hs).mul_const _) (.of_forall fun h => ?_)
    · rw [Real.norm_of_nonneg (mul_nonneg (q_pos hs _).le (q_pos ht _).le)]
      exact mul_le_mul_of_nonneg_left (q_le ht _) (q_pos hs _).le
    · exact ((q_cont ht).comp (by fun_prop)).const_mul _
  have hF0 : ∀ a, 0 ≤ F a := fun a => integral_nonneg fun h => mul_nonneg (q_pos hs _).le (q_pos ht _).le
  have ms := (q_cont hs).measurable.ennreal_ofReal
  have mt := (q_cont ht).measurable.ennreal_ofReal
  have key : volume.withDensity (fun a => ENNReal.ofReal (F a)) = nu (s + t) := by
    rw [← nu_conv hs ht]
    refine Measure.ext_of_lintegral _ fun f hf => ?_
    rw [Measure.lintegral_conv hf, lintegral_withDensity_eq_lintegral_mul _
      hc.measurable.ennreal_ofReal hf]
    have m1 : Measurable fun x : ℝ => ∫⁻ y, f (x + y) ∂nu t :=
      (hf.comp measurable_add).lintegral_prod_right'
    unfold nu at m1 ⊢
    rw [lintegral_withDensity_eq_lintegral_mul _ ms m1]
    simp only [Pi.mul_apply]
    have e1 : ∀ x : ℝ, ENNReal.ofReal (q s x) * ∫⁻ y, f (x + y) ∂volume.withDensity
        (fun h => ENNReal.ofReal (q t h)) =
        ∫⁻ a, ENNReal.ofReal (q s x) * (ENNReal.ofReal (q t (a - x)) * f a) := by
      intro x
      have hw := lintegral_withDensity_eq_lintegral_mul volume mt (hf.comp (measurable_const_add x))
      simp only [Function.comp_def, Pi.mul_apply] at hw
      have hc := lintegral_const_mul (μ := volume) (ENNReal.ofReal (q s x))
        ((mt.comp (measurable_id.sub_const x)).mul hf)
      simp only [Function.comp_def, Pi.mul_apply, id_eq] at hc
      rw [hw, hc]
      congr 1
      rw [← lintegral_add_left_eq_self (fun a => ENNReal.ofReal (q t (a - x)) * f a) x]
      simp
    simp only [e1]
    rw [lintegral_lintegral_swap (by
      have a1 : Measurable fun p : ℝ × ℝ => ENNReal.ofReal (q s p.1) := ms.comp measurable_fst
      have a2 : Measurable fun p : ℝ × ℝ => ENNReal.ofReal (q t (p.2 - p.1)) :=
        mt.comp (measurable_snd.sub measurable_fst)
      exact (a1.mul (a2.mul (hf.comp measurable_snd))).aemeasurable)]
    refine lintegral_congr fun a => ?_
    simp only [← mul_assoc]
    have hw := lintegral_mul_const (μ := volume) (f a) (ms.mul (mt.comp (measurable_const_sub a)))
    simp only [Function.comp_def, Pi.mul_apply] at hw
    rw [hw]
    congr 1
    simp only [hF]
    rw [ ofReal_integral_eq_lintegral_ofReal (q_prod_int hs ht a)
      (.of_forall fun h => mul_nonneg (q_pos hs _).le (q_pos ht _).le)]
    exact lintegral_congr fun h => ENNReal.ofReal_mul (q_pos hs _).le
  have h1 := (withDensity_eq_iff hc.measurable.ennreal_ofReal.aemeasurable
    (q_cont hst).measurable.ennreal_ofReal.aemeasurable (by
      have := key ▸ (nu_fin hst).measure_univ_lt_top.ne
      rwa [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ] at this)).1 key
  have h2 : F =ᵐ[volume] q (s + t) := by
    filter_upwards [h1] with a ha
    exact (ENNReal.ofReal_eq_ofReal_iff (hF0 a) (q_pos hst a).le).1 ha
  exact congrFun ((hc.ae_eq_iff_eq volume (q_cont hst)).1 h2) a

end CriticalFK.P158
