import CriticalFK.P453Homog
import CriticalFK.P453Strip

/-! P453: `S42.Q11_product`. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace CriticalFK.P453

/-- Finite measures on `(0,∞)` with the same `∫ x^{it}` are equal. -/
theorem mel_ext {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hμ : ∀ᵐ x ∂μ, 0 < x) (hν : ∀ᵐ x ∂ν, 0 < x)
    (h : ∀ t : ℝ, mel μ (t * Complex.I) = mel ν (t * Complex.I)) : μ = ν := by
  have hc : ∀ {ρ : Measure ℝ}, (∀ᵐ x ∂ρ, 0 < x) → ∀ t : ℝ, charFun (ρ.map Real.log) t = mel ρ (t * Complex.I) := by
    intro ρ hρ t
    rw [charFun_apply_real, integral_map Real.measurable_log.aemeasurable (by fun_prop), mel]
    refine integral_congr_ae ?_
    filter_upwards [hρ] with x hx
    rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hx.ne'), ← Complex.ofReal_log hx.le]
    congr 1; ring
  have h1 : μ.map Real.log = ν.map Real.log := by
    have := Measure.isFiniteMeasure_map μ Real.log
    have := Measure.isFiniteMeasure_map ν Real.log
    refine Measure.ext_of_charFun (funext fun t => ?_)
    rw [hc hμ, hc hν, h]
  have back : ∀ {ρ : Measure ℝ}, (∀ᵐ x ∂ρ, 0 < x) → (ρ.map Real.log).map Real.exp = ρ := by
    intro ρ hρ
    rw [Measure.map_map Real.measurable_exp Real.measurable_log]
    conv_rhs => rw [← Measure.map_id (μ := ρ)]
    exact Measure.map_congr (hρ.mono fun x hx => Real.exp_log hx)
  rw [← back hμ, h1, back hν]

section
variable {ν : Measure ℝ} [IsFiniteMeasure ν]

theorem int_rpow (h0 : ∀ᵐ x ∂ν, 0 < x) {b : ℝ} (hb : Integrable (fun x : ℝ => x ^ b) ν) {s : ℝ} (h1 : 0 ≤ s) (h2 : s ≤ b) :
    Integrable (fun x : ℝ => x ^ s) ν ∧ ∫ x, x ^ s ∂ν ≤ ∫ x, (1 + x ^ b) ∂ν := by
  have hle : ∀ᵐ x ∂ν, x ^ s ≤ 1 + x ^ b := by
    filter_upwards [h0] with x hx
    rcases le_total x 1 with h | h
    · linarith [Real.rpow_le_one hx.le h h1, Real.rpow_nonneg hx.le b]
    · linarith [Real.rpow_le_rpow_of_exponent_le h h2]
  have hi : Integrable (fun x : ℝ => 1 + x ^ b) ν := (integrable_const 1).add hb
  have h3 : Integrable (fun x : ℝ => x ^ s) ν := by
    refine hi.mono' (by fun_prop) ?_
    filter_upwards [hle, h0] with x hx hx0
    rwa [Real.norm_of_nonneg (Real.rpow_nonneg hx0.le s)]
  exact ⟨h3, integral_mono_ae h3 hi hle⟩

theorem mel_bound (h0 : ∀ᵐ x ∂ν, 0 < x) {b : ℝ} (hb : Integrable (fun x : ℝ => x ^ b) ν) {z : ℂ} (h1 : 0 ≤ z.re) (h2 : z.re ≤ b) :
    ‖mel ν z‖ ≤ ∫ x, (1 + x ^ b) ∂ν := by
  refine (norm_integral_le_integral_norm _).trans (le_trans (le_of_eq ?_) (int_rpow h0 hb h1 h2).2)
  exact integral_congr_ae (h0.mono fun x hx => Complex.norm_cpow_eq_rpow_re_of_pos hx z)

theorem mel_diff (h0 : ∀ᵐ x ∂ν, 0 < x) {b : ℝ} (hb : Integrable (fun x : ℝ => x ^ b) ν) :
    DifferentiableOn ℂ (mel ν) {z | 0 < z.re ∧ z.re < b} := by
  have e : mel ν = complexMGF Real.log ν := by
    funext z
    refine integral_congr_ae (h0.mono fun x hx => ?_)
    simp only
    rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hx.ne'), ← Complex.ofReal_log hx.le, mul_comm]
  rw [e]
  refine differentiableOn_complexMGF.mono fun z hz => ?_
  have hs : Ioo 0 b ⊆ integrableExpSet Real.log ν := fun s hs => by
    refine (int_rpow h0 hb hs.1.le hs.2.le).1.congr (h0.mono fun x hx => ?_)
    simp only [Real.rpow_def_of_pos hx, mul_comm]
  exact interior_maximal hs isOpen_Ioo hz

end

/-- `1/(Γ(z) Γ(2-z))` grows at most like `exp (π |Im z|)`. -/
theorem inv_gamma_bound {z : ℂ} (h : 1 ≤ |z.im|) :
    ‖(Complex.Gamma z)⁻¹ * (Complex.Gamma (2 - z))⁻¹‖ ≤ Real.exp (Real.pi * |z.im|) := by
  have h1 : (1 : ℂ) - z ≠ 0 := by
    intro e
    have := congrArg Complex.im e
    simp only [Complex.sub_im, Complex.one_im, zero_sub, Complex.zero_im, neg_eq_zero] at this
    rw [this] at h; norm_num at h
  have e1 : Complex.Gamma (2 - z) = (1 - z) * Complex.Gamma (1 - z) := by
    rw [← Complex.Gamma_add_one _ h1]; congr 1; ring
  have e2 : (Complex.Gamma z)⁻¹ * (Complex.Gamma (2 - z))⁻¹ = Complex.sin (Real.pi * z) / (Real.pi * (1 - z)) := by
    rw [e1, mul_inv, mul_left_comm, ← mul_inv, Complex.Gamma_mul_Gamma_one_sub, inv_div]
    field_simp
  have h2 : ‖Complex.sin (Real.pi * z)‖ ≤ Real.exp (Real.pi * |z.im|) := by
    have hi : ((Real.pi : ℂ) * z).im = Real.pi * z.im := Complex.im_ofReal_mul _ _
    have a1 : ‖Complex.exp (-(Real.pi * z) * Complex.I)‖ ≤ Real.exp (Real.pi * |z.im|) := by
      rw [Complex.norm_exp]
      refine Real.exp_le_exp.2 ?_
      have : (-((Real.pi : ℂ) * z) * Complex.I).re = Real.pi * z.im := by simp
      rw [this]; exact mul_le_mul_of_nonneg_left (le_abs_self _) Real.pi_pos.le
    have a2 : ‖Complex.exp ((Real.pi * z) * Complex.I)‖ ≤ Real.exp (Real.pi * |z.im|) := by
      rw [Complex.norm_exp]
      refine Real.exp_le_exp.2 ?_
      have : (((Real.pi : ℂ) * z) * Complex.I).re = Real.pi * -z.im := by simp
      rw [this]; exact mul_le_mul_of_nonneg_left (neg_le_abs _) Real.pi_pos.le
    rw [Complex.sin, norm_div, norm_mul, Complex.norm_I, mul_one, Complex.norm_ofNat]
    linarith [norm_sub_le (Complex.exp (-(Real.pi * z) * Complex.I)) (Complex.exp ((Real.pi * z) * Complex.I))]
  have h3 : 1 ≤ ‖(Real.pi : ℂ) * (1 - z)‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
    have h4 : 1 ≤ ‖(1 : ℂ) - z‖ := h.trans (by simpa using Complex.abs_im_le_norm (1 - z))
    nlinarith [Real.pi_gt_three]
  rw [e2, norm_div]
  exact (div_le_self (norm_nonneg _) h3).trans h2

section
variable {f : ℝ → ℝ≥0∞} {c : ℝ}

/-- The quotient which has period `1/2`. -/
def RR (f : ℝ → ℝ≥0∞) (z : ℂ) : ℂ :=
  mel (mm.withDensity f) z * mel (mm.withDensity f) (z - 1 / 2) * ((Complex.Gamma z)⁻¹ * (Complex.Gamma (2 - z))⁻¹)

theorem mel_symm (hf : Measurable f) {d : ℝ} (hs : f =ᵐ[mm] fun x => ENNReal.ofReal (x ^ d) * f x⁻¹) (z : ℂ) :
    mel (mm.withDensity f) z = mel (mm.withDensity f) (-d - z) := by
  rw [mel_congr hs, mel_rpow (φ := fun x => f x⁻¹) (hf.comp measurable_inv), mel_inv hf]
  congr 1; ring

theorem mel_gg (hf : Measurable f) {z : ℂ} (h0 : 0 < z.re) (h2 : z.re < 2) :
    mel (mm.withDensity (gg c f)) z =
      (ENNReal.ofReal c).toReal * (Complex.Gamma z * Complex.Gamma (2 - z) * mel (mm.withDensity f) (z - 1)) := by
  rw [show gg c f = fun x => ENNReal.ofReal c * cv kap (ff f) x from rfl, mel_const (cv_meas kap_meas (ff_meas hf)),
    mel_cv kap_meas (ff_meas hf), mel_kap h0 h2, show ff f = fun x => ENNReal.ofReal (x ^ (-1 : ℝ)) * f x from rfl, mel_rpow hf]
  congr 3; push_cast; ring

theorem RR_period (hc : 0 < c) (hf : Measurable f) (hs : f =ᵐ[mm] fun x => ENNReal.ofReal (x ^ (-3 / 2 : ℝ)) * f x⁻¹)
    (hg : gg c f =ᵐ[mm] fun x => ENNReal.ofReal (x ^ (-5 / 2 : ℝ)) * gg c f x⁻¹) (z : ℂ) (h1 : 1 / 2 < z.re) (h2 : z.re < 1) :
    RR f (z + 1 / 2) = RR f z := by
  have e1 := mel_symm (gg_meas hf) hg (z + 1 / 2)
  rw [mel_gg hf (by simp; linarith) (by simp; linarith), mel_gg hf (by simp; linarith) (by simp; linarith)] at e1
  have hc' : ((ENNReal.ofReal c).toReal : ℂ) ≠ 0 := by
    rw [ENNReal.toReal_ofReal hc.le]; exact_mod_cast hc.ne'
  have e2 := mul_left_cancel₀ hc' e1
  have e3 := mel_symm hf hs (z + 1 / 2)
  rw [show -((-5 / 2 : ℝ) : ℂ) - (z + 1 / 2) - 1 = -((-3 / 2 : ℝ) : ℂ) - (z + 1 / 2) by push_cast; ring, ← e3,
    show z + 1 / 2 - 1 = z - 1 / 2 by ring, show 2 - (z + 1 / 2) = 3 / 2 - z by ring,
    show -((-5 / 2 : ℝ) : ℂ) - (z + 1 / 2) = 2 - z by push_cast; ring, show 2 - (2 - z) = z by ring] at e2
  have g1 : Complex.Gamma z ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by linarith)
  have g2 : Complex.Gamma (2 - z) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)
  have g3 : Complex.Gamma (z + 1 / 2) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)
  have g4 : Complex.Gamma (3 / 2 - z) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)
  rw [RR, RR, show z + 1 / 2 - 1 / 2 = z by ring, show 2 - (z + 1 / 2) = 3 / 2 - z by ring]
  clear e1 e3
  generalize mel (mm.withDensity f) (z + 1 / 2) = N1 at e2 ⊢
  generalize mel (mm.withDensity f) (z - 1 / 2) = N2 at e2 ⊢
  generalize mel (mm.withDensity f) z = N0 at e2 ⊢
  generalize Complex.Gamma (z + 1 / 2) = G3 at e2 g3 ⊢
  generalize Complex.Gamma (3 / 2 - z) = G4 at e2 g4 ⊢
  generalize Complex.Gamma (2 - z) = G2 at e2 g2 ⊢
  generalize Complex.Gamma z = G1 at e2 g1 ⊢
  field_simp
  linear_combination (-N0) * e2

/-- **The transform of the convolution is that of `k (1+x)^{-2}`.** -/
theorem RR_const (hc : 0 < c) (hf : Measurable f) (hfin : ∫⁻ x, f x ∂mm ≠ ⊤)
    (hs : f =ᵐ[mm] fun x => ENNReal.ofReal (x ^ (-3 / 2 : ℝ)) * f x⁻¹)
    (hg : gg c f =ᵐ[mm] fun x => ENNReal.ofReal (x ^ (-5 / 2 : ℝ)) * gg c f x⁻¹) : ∀ z ∈ strip, RR f z = RR f 1 := by
  have i1 : IsFiniteMeasure (mm.withDensity f) := isFiniteMeasure_withDensity hfin
  have h0 := ae_pos_wd f
  have hb : Integrable (fun x : ℝ => x ^ (3 / 2 : ℝ)) (mm.withDensity f) := by
    refine ⟨by fun_prop, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (h0.mono fun x hx => Real.rpow_nonneg hx.le _),
      lintegral_withDensity_eq_lintegral_mul _ hf (by fun_prop)]
    have := symm_moment hf hs 0
    norm_num at this
    simp only [Pi.mul_apply, mul_comm (f _)]
    rw [← this]; exact hfin.lt_top
  have hd := mel_diff h0 hb
  refine strip_const (C := (∫ x, (1 + x ^ (3 / 2 : ℝ)) ∂mm.withDensity f) * ∫ x, (1 + x ^ (3 / 2 : ℝ)) ∂mm.withDensity f)
    ?_ (RR_period hc hf hs hg) fun z hz h1 => ?_
  · refine ((hd.mono fun z hz => ⟨by linarith [hz.1], hz.2⟩).mul
      (hd.comp (f := fun z : ℂ => z - 1 / 2) (by fun_prop) fun z hz => ?_)).mul
      (Complex.differentiable_one_div_Gamma.differentiableOn.mul
        ((Complex.differentiable_one_div_Gamma.comp (f := fun z : ℂ => 2 - z) (by fun_prop)).differentiableOn))
    have := hz.1; have := hz.2
    constructor <;> simp <;> linarith
  · rw [RR, norm_mul, norm_mul]
    have := hz.1; have := hz.2
    have b1 := mel_bound h0 hb (z := z) (by linarith) (by linarith)
    have b2 := mel_bound h0 hb (z := z - 1 / 2) (by simp; linarith) (by simp; linarith)
    have b0 := (norm_nonneg _).trans b1
    exact mul_le_mul (mul_le_mul b1 b2 (norm_nonneg _) b0) (inv_gamma_bound h1) (norm_nonneg _) (mul_nonneg b0 b0)

/-- The convolution is `k (1+x)^{-2}`. -/
theorem cv_eq (hc : 0 < c) (hf : Measurable f) (hfin : ∫⁻ x, f x ∂mm ≠ ⊤) (hne : ¬ f =ᵐ[mm] 0)
    (hs : f =ᵐ[mm] fun x => ENNReal.ofReal (x ^ (-3 / 2 : ℝ)) * f x⁻¹)
    (hg : gg c f =ᵐ[mm] fun x => ENNReal.ofReal (x ^ (-5 / 2 : ℝ)) * gg c f x⁻¹) :
    ∃ k : ℝ≥0∞, 0 < k ∧ k < ⊤ ∧ cv f (fh f) =ᵐ[mm] fun x => k * kap x := by
  have mr : ∀ a : ℝ, Measurable fun x : ℝ => ENNReal.ofReal (x ^ a) := fun a => by fun_prop
  have hh : Measurable (cv f (fh f)) := cv_meas hf (fh_meas hf)
  have i1 : IsFiniteMeasure (mm.withDensity f) := isFiniteMeasure_withDensity hfin
  -- all moments between `0` and `3/2`
  have hmom : ∀ a : ℝ, 0 ≤ a → a ≤ 3 / 2 → ∫⁻ x, ENNReal.ofReal (x ^ a) * f x ∂mm ≠ ⊤ := by
    intro a h1 h2
    have h3 := symm_moment hf hs 0
    norm_num at h3
    refine ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hfin, h3 ▸ hfin⟩) ?_
    rw [← lintegral_add_left hf]
    refine lintegral_mono_ae ?_
    filter_upwards [ae_pos] with x hx
    rw [← one_add_mul]
    gcongr
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rcases le_total x 1 with h | h
    · linarith [Real.rpow_le_one hx.le h h1, Real.rpow_nonneg hx.le (3 / 2)]
    · linarith [Real.rpow_le_rpow_of_exponent_le h h2]
  have hmne : ∀ a : ℝ, ∫⁻ x, ENNReal.ofReal (x ^ a) * f x ∂mm ≠ 0 := by
    intro a h
    replace h := (lintegral_eq_zero_iff (f := fun x => ENNReal.ofReal (x ^ a) * f x) ((mr a).mul hf)).1 h
    refine hne ?_
    filter_upwards [h, ae_pos] with x hx h0
    exact (mul_eq_zero.1 hx).resolve_left (by simpa using Real.rpow_pos_of_pos h0 a)
  let k : ℝ≥0∞ := ∫⁻ x, ENNReal.ofReal (x ^ (1 : ℝ)) * cv f (fh f) x ∂mm
  have hk : k = (∫⁻ x, ENNReal.ofReal (x ^ (1 : ℝ)) * f x ∂mm) * ∫⁻ x, ENNReal.ofReal (x ^ (1 / 2 : ℝ)) * f x ∂mm := by
    show ∫⁻ x, ENNReal.ofReal (x ^ (1 : ℝ)) * cv f (fh f) x ∂mm = _
    rw [cv_moment hf (fh_meas hf)]
    congr 1
    refine lintegral_congr_ae ?_
    filter_upwards [ae_pos] with x hx
    rw [fh, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add hx]; norm_num
  have hk0 : k ≠ 0 := by rw [hk]; exact mul_ne_zero (hmne _) (hmne _)
  have hkt : k ≠ ⊤ := by rw [hk]; exact ENNReal.mul_ne_top (hmom _ (by norm_num) (by norm_num)) (hmom _ (by norm_num) (by norm_num))
  -- the transform
  have hP : ∀ z, mel (mm.withDensity (cv f (fh f))) z = mel (mm.withDensity f) z * mel (mm.withDensity f) (z - 1 / 2) := by
    intro z
    rw [mel_cv hf (fh_meas hf), show fh f = fun x => ENNReal.ofReal (x ^ (-1 / 2 : ℝ)) * f x from rfl, mel_rpow hf]
    congr 2; push_cast; ring
  have hR := RR_const hc hf hfin hs hg
  have hPz : ∀ z ∈ strip, mel (mm.withDensity (cv f (fh f))) z = RR f 1 * mel (mm.withDensity kap) z := by
    intro z hz
    have := hz.1; have := hz.2
    rw [← hR z hz, hP, mel_kap (by linarith) (by linarith), RR]
    have g1 : Complex.Gamma z ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by linarith)
    have g2 : Complex.Gamma (2 - z) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)
    field_simp
  have hkap1 : mel (mm.withDensity kap) 1 = 1 := by
    rw [mel_kap (by simp) (by simp)]; norm_num
  have hP1 : mel (mm.withDensity (cv f (fh f))) 1 = k.toReal := by
    have e : mel (mm.withDensity (cv f (fh f))) 1 = ((∫ x, x ^ (1 : ℝ) ∂mm.withDensity (cv f (fh f)) : ℝ) : ℂ) := by
      rw [mel, ← integral_complex_ofReal]; simp
    rw [e, integral_eq_lintegral_of_nonneg_ae ((ae_pos_wd _).mono fun x hx => Real.rpow_nonneg hx.le _) (by fun_prop),
      lintegral_withDensity_eq_lintegral_mul _ hh (mr 1)]
    simp only [Pi.mul_apply, mul_comm (cv f (fh f) _)]
    rfl
  have hR1 : RR f 1 = k.toReal := by
    have := hPz 1 one_mem_strip
    rw [hkap1, mul_one, hP1] at this; exact this.symm
  -- equality of the measures with the density `x`
  let u : ℝ → ℝ≥0∞ := fun x => ENNReal.ofReal (x ^ (1 : ℝ)) * cv f (fh f) x
  let v : ℝ → ℝ≥0∞ := fun x => ENNReal.ofReal (x ^ (1 : ℝ)) * (k * kap x)
  have hkk : Measurable fun x => k * kap x := kap_meas.const_mul k
  have hu : Measurable u := (mr 1).mul hh
  have hv : Measurable v := (mr 1).mul hkk
  have hvfin : ∫⁻ x, v x ∂mm ≠ ⊤ := by
    have e : ∫⁻ x, v x ∂mm = k * ∫⁻ x in Ioi (0 : ℝ), kap x := by
      rw [lint_mm hv, ← lintegral_const_mul' _ _ hkt]
      refine setLIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
      have hx : 0 < x := hx
      simp only [v]
      rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), Real.rpow_one, inv_mul_cancel₀ hx.ne', ENNReal.ofReal_one, one_mul]
    rw [e]
    refine ENNReal.mul_ne_top hkt ?_
    have hi : IntegrableOn (fun x : ℝ => (x + 1) ^ (-2 : ℝ)) (Ioi 0) :=
      integrableOn_add_rpow_Ioi_of_lt (by norm_num) (by norm_num)
    have := hi.lintegral_lt_top.ne
    simpa only [kap, add_comm] using this
  have f1 : IsFiniteMeasure (mm.withDensity u) := isFiniteMeasure_withDensity hkt
  have f2 : IsFiniteMeasure (mm.withDensity v) := isFiniteMeasure_withDensity hvfin
  have hmeas : mm.withDensity u = mm.withDensity v := by
    refine mel_ext (ae_pos_wd _) (ae_pos_wd _) fun t => ?_
    have hz : (t * Complex.I + (1 : ℝ) : ℂ) ∈ strip := by constructor <;> simp <;> norm_num
    rw [mel_rpow hh, mel_rpow hkk, hPz _ hz, mel_const kap_meas, hR1]
  refine ⟨k, pos_iff_ne_zero.2 hk0, hkt.lt_top, ?_⟩
  filter_upwards [(withDensity_eq_iff hu.aemeasurable hv.aemeasurable hkt).1 hmeas, ae_pos] with x hx h0
  exact (ENNReal.mul_right_inj (by simpa using h0) ENNReal.ofReal_ne_top).1 hx

end

/-- **(C1) for the masses.** -/
theorem Q11_product_of : CriticalFK.S42.Q11_product := by
  intro n1 n3 c hM
  obtain ⟨f, hf, h⟩ := exists_profile hM.meas1 fun t ht => n1_scale hM ht
  have hs := profile_symm h (n1_symm hM)
  have hg := profile_symm (n3_profile hM hf h) hM.symm
  have hne : ¬ f =ᵐ[mm] 0 := by
    intro h0
    have h1 := ae_ratio (P := fun x => f x = 0) (hf (measurableSet_singleton 0)) h0
    obtain ⟨_, a2, a3⟩ := EE_LL hM zero_le_one zero_le_one (by norm_num)
    have : LL n1 1 1 = 0 := by
      rw [LL, lintegral_congr_ae (g := fun _ => 0), lintegral_zero]
      filter_upwards [h, h1] with p hp hp1
      rw [hp, hp1, mul_zero, mul_zero]
    rw [a3, ENNReal.inv_eq_zero] at this
    exact a2 this
  obtain ⟨k, k0, kt, hk⟩ := cv_eq hM.pos hf (f_finite hM hf h) hne hs hg
  refine ⟨k, k0, kt, ?_⟩
  have h1 := ae_ratio (P := fun x => cv f (fh f) x = k * kap x)
    (measurableSet_eq_fun (cv_meas hf (fh_meas hf)) (kap_meas.const_mul k)) hk
  filter_upwards [product_profile hf hs h, h1, quad_pos] with p h2 h3 h0
  obtain ⟨hx, hy⟩ := h0
  rw [h2, h3, kap, mul_left_comm, ← ENNReal.ofReal_mul (by positivity), ← Real.mul_rpow hy.le (by positivity)]
  congr 3; field_simp; ring

end CriticalFK.P453
