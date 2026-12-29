import CriticalFK.P453Laplace

/-! P453: `n₁(a,T) = T^{-3/2} f(a/T)`, `n₃(a,T) = T^{-5/2} g(a/T)`, and the integrals of f and g. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace CriticalFK.P453

theorem mp_ratio {a : ℝ} (ha : 0 < a) : MeasurePreserving (fun x : ℝ => a * x⁻¹) mm mm := by
  refine ⟨by fun_prop, Measure.ext_of_lintegral _ fun F hF => ?_⟩
  rw [lintegral_map hF (by fun_prop), lint_inv (F := fun x => F (a * x)) (by fun_prop), lint_scale ha hF]

theorem ae_swap {P : ℝ × ℝ → Prop} (h : ∀ᵐ p ∂volume.restrict S41.quadrant, P p) :
    ∀ᵐ p ∂volume.restrict S41.quadrant, P p.swap := by
  rw [quad_eq] at h ⊢; exact Measure.measurePreserving_swap.quasiMeasurePreserving.ae h

theorem ae_of_ratio {P : ℝ → Prop} (h : ∀ᵐ p ∂volume.restrict S41.quadrant, P (p.1 / p.2)) : ∀ᵐ x ∂mm, P x := by
  rw [quad_eq] at h
  have h1 := (Measure.ae_ae_of_ae_prod h).and (ae_restrict_mem measurableSet_Ioi)
  have : (ae (volume.restrict (Ioi (0 : ℝ)))).NeBot := ae_neBot.2 (by simp [Measure.restrict_eq_zero])
  obtain ⟨a, h2, ha⟩ := h1.exists
  have ha : 0 < a := ha
  have h3 := (mp_ratio ha).quasiMeasurePreserving.ae (ae_mm_iff.2 h2)
  filter_upwards [h3, ae_pos] with x hx h0
  have e : a / (a * x⁻¹) = x := by field_simp
  simpa only [e] using hx

theorem ae_ratio {P : ℝ → Prop} (hP : MeasurableSet {x | P x}) (h : ∀ᵐ x ∂mm, P x) :
    ∀ᵐ p ∂volume.restrict S41.quadrant, P (p.1 / p.2) := by
  rw [quad_eq]
  refine (Measure.ae_prod_iff_ae_ae (p := fun p : ℝ × ℝ => P (p.1 / p.2))
    ((by fun_prop : Measurable fun p : ℝ × ℝ => p.1 / p.2) hP)).2 ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with a ha
  exact ae_mm_iff.1 (((mp_ratio ha).quasiMeasurePreserving.ae h).mono fun x hx => by simpa [div_eq_mul_inv] using hx)

theorem lint_exp : ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-t)) = 1 := by
  have h := integral_exp_neg_Ioi_zero
  rw [← ENNReal.ofReal_one, ← h, ofReal_integral_eq_lintegral_ofReal]
  · by_contra hn
    rw [integral_undef hn] at h
    exact zero_ne_one h
  · exact .of_forall fun y => (Real.exp_pos _).le

/-- A homogeneous density is a function of the ratio. -/
theorem exists_profile {n : ℝ → ℝ → ℝ≥0∞} (m : Measurable fun p : ℝ × ℝ => n p.1 p.2) {d : ℝ}
    (h : ∀ t : ℝ, 0 < t → ∀ᵐ p ∂volume.restrict S41.quadrant, n (t * p.1) (t * p.2) = ENNReal.ofReal (t ^ d) * n p.1 p.2) :
    ∃ f : ℝ → ℝ≥0∞, Measurable f ∧ ∀ᵐ p ∂volume.restrict S41.quadrant, n p.1 p.2 = ENNReal.ofReal (p.2 ^ d) * f (p.1 / p.2) := by
  have mt : ∀ {Y : Type} [MeasurableSpace Y] {u v : Y → ℝ}, Measurable u → Measurable v → Measurable fun y => n (u y) (v y) :=
    fun hu hv => m.comp (hu.prodMk hv)
  let f : ℝ → ℝ≥0∞ := fun x => ∫⁻ s in Ioi 0, ENNReal.ofReal (s ^ (-d) * Real.exp (-s)) * n (x * s) s
  have hm : Measurable fun p : ℝ × ℝ => ENNReal.ofReal (p.2 ^ (-d) * Real.exp (-p.2)) * n (p.1 * p.2) p.2 :=
    (by fun_prop : Measurable fun p : ℝ × ℝ => ENNReal.ofReal (p.2 ^ (-d) * Real.exp (-p.2))).mul
      (mt (measurable_fst.mul measurable_snd) measurable_snd)
  refine ⟨f, hm.lintegral_prod_right', ?_⟩
  have h1 : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), ∀ᵐ p ∂volume.restrict S41.quadrant,
      n (t * p.1) (t * p.2) = ENNReal.ofReal (t ^ d) * n p.1 p.2 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht using h t ht
  have hs : MeasurableSet {q : ℝ × (ℝ × ℝ) | n (q.1 * q.2.1) (q.1 * q.2.2) = ENNReal.ofReal (q.1 ^ d) * n q.2.1 q.2.2} :=
    measurableSet_eq_fun (mt (by fun_prop) (by fun_prop))
      ((by fun_prop : Measurable fun q : ℝ × (ℝ × ℝ) => ENNReal.ofReal (q.1 ^ d)).mul (mt (by fun_prop) (by fun_prop)))
  have h2 := (Measure.ae_ae_comm hs).1 h1
  filter_upwards [h2, quad_pos] with p hp h0
  obtain ⟨a, T⟩ := p
  obtain ⟨ha, hT⟩ : 0 < a ∧ 0 < T := h0
  simp only at hp ⊢
  have e : f (a / T) = ENNReal.ofReal (T ^ (-d)) * n a T := by
    calc f (a / T) = ENNReal.ofReal T * ∫⁻ t in Ioi (0 : ℝ),
          ENNReal.ofReal ((T * t) ^ (-d) * Real.exp (-(T * t))) * n (a / T * (T * t)) (T * t) := lint_Ioi_scale hT _
      _ = ENNReal.ofReal T * ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-(T * t))) * (ENNReal.ofReal (T ^ (-d)) * n a T) := by
          congr 1
          refine lintegral_congr_ae ?_
          filter_upwards [hp, ae_restrict_mem measurableSet_Ioi] with t ht h0
          have h0 : 0 < t := h0
          rw [show a / T * (T * t) = t * a by field_simp, show T * t = t * T by ring, ht, ← mul_assoc, ← mul_assoc,
            ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          congr 2
          rw [Real.mul_rpow h0.le hT.le, Real.rpow_neg h0.le]
          have := (Real.rpow_pos_of_pos h0 d).ne'
          field_simp
      _ = ENNReal.ofReal (T ^ (-d)) * n a T := by
          rw [lintegral_mul_const _ (by fun_prop), ← mul_assoc,
            ← lint_Ioi_scale hT (fun t => ENNReal.ofReal (Real.exp (-t))), lint_exp, one_mul]
  rw [e, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add hT]
  simp

/-- The profile of a symmetric density. -/
theorem profile_symm {n : ℝ → ℝ → ℝ≥0∞} {d : ℝ} {f : ℝ → ℝ≥0∞}
    (h : ∀ᵐ p ∂volume.restrict S41.quadrant, n p.1 p.2 = ENNReal.ofReal (p.2 ^ d) * f (p.1 / p.2))
    (hs : ∀ᵐ p ∂volume.restrict S41.quadrant, n p.2 p.1 = n p.1 p.2) :
    f =ᵐ[mm] fun x => ENNReal.ofReal (x ^ d) * f x⁻¹ := by
  refine ae_of_ratio (P := fun x => f x = ENNReal.ofReal (x ^ d) * f x⁻¹) ?_
  filter_upwards [h, ae_swap h, hs, quad_pos] with p h1 h2 h3 h0
  obtain ⟨a, T⟩ := p
  obtain ⟨ha, hT⟩ : 0 < a ∧ 0 < T := h0
  simp only [Prod.fst_swap, Prod.snd_swap] at h1 h2 h3 ⊢
  rw [h3, h1] at h2
  have h4 := congrArg (fun x => ENNReal.ofReal (T ^ (-d)) * x) h2
  rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add hT] at h4
  have e : (a / T) ^ d = T ^ (-d) * a ^ d := by
    rw [Real.div_rpow ha.le hT.le, Real.rpow_neg hT.le, div_eq_mul_inv, mul_comm]
  rw [inv_div, e]
  simpa using h4

theorem symm_moment {f : ℝ → ℝ≥0∞} (hf : Measurable f) {d : ℝ} (hs : f =ᵐ[mm] fun x => ENNReal.ofReal (x ^ d) * f x⁻¹) (a : ℝ) :
    ∫⁻ x, ENNReal.ofReal (x ^ a) * f x ∂mm = ∫⁻ x, ENNReal.ofReal (x ^ (-d - a)) * f x ∂mm := by
  rw [← lint_inv (F := fun x => ENNReal.ofReal (x ^ (-d - a)) * f x) (by fun_prop)]
  refine lintegral_congr_ae ?_
  filter_upwards [hs, ae_pos] with x hx h0
  rw [hx, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add h0, Real.inv_rpow h0.le, ← Real.rpow_neg h0.le]
  congr 3; ring

section
variable {n1 n3 : ℝ → ℝ → ℝ≥0∞} {c : ℝ} {f : ℝ → ℝ≥0∞}

def ff (f : ℝ → ℝ≥0∞) (x : ℝ) : ℝ≥0∞ := ENNReal.ofReal (x ^ (-1 : ℝ)) * f x
def gg (c : ℝ) (f : ℝ → ℝ≥0∞) (x : ℝ) : ℝ≥0∞ := ENNReal.ofReal c * cv kap (ff f) x
def fh (f : ℝ → ℝ≥0∞) (x : ℝ) : ℝ≥0∞ := ENNReal.ofReal (x ^ (-1 / 2 : ℝ)) * f x

theorem ff_meas (hf : Measurable f) : Measurable (ff f) := by unfold ff; fun_prop
theorem fh_meas (hf : Measurable f) : Measurable (fh f) := by unfold fh; fun_prop
theorem gg_meas (hf : Measurable f) : Measurable (gg c f) := (cv_meas kap_meas (ff_meas hf)).const_mul _

/-- (C2) for the profiles. -/
theorem n3_profile (hM : S42.Masses n1 n3 c) (hf : Measurable f)
    (h : ∀ᵐ p ∂volume.restrict S41.quadrant, n1 p.1 p.2 = ENNReal.ofReal (p.2 ^ (-3 / 2 : ℝ)) * f (p.1 / p.2)) :
    ∀ᵐ p ∂volume.restrict S41.quadrant, n3 p.1 p.2 = ENNReal.ofReal (p.2 ^ (-5 / 2 : ℝ)) * gg c f (p.1 / p.2) := by
  have h1 := ae_swap h
  rw [quad_eq] at h1
  have h2 : ∀ᵐ p ∂volume.restrict S41.quadrant, ∀ᵐ m ∂volume.restrict (Ioi (0 : ℝ)),
      n1 m p.2 = ENNReal.ofReal (p.2 ^ (-3 / 2 : ℝ)) * f (m / p.2) := by
    rw [quad_eq]; exact Measure.quasiMeasurePreserving_snd.ae (Measure.ae_ae_of_ae_prod h1)
  filter_upwards [hM.second, h2, quad_pos] with p h3 h4 h0
  obtain ⟨l, T⟩ := p
  obtain ⟨hl, hT⟩ : 0 < l ∧ 0 < T := h0
  simp only at h3 h4 ⊢
  have hk : Measurable fun y => kap (l / T / y) * ff f y := (kap_meas.comp (by fun_prop)).mul (ff_meas hf)
  rw [h3, gg, mul_left_comm]
  congr 1
  rw [lintegral_congr_ae (g := fun m => ENNReal.ofReal ((l + m) ^ (-2 : ℝ)) * (ENNReal.ofReal (T ^ (-3 / 2 : ℝ)) * f (m / T)))
    (h4.mono fun m hm => by simp only [hm]), lint_Ioi_scale hT, cv, lint_mm hk, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
  have hs : 0 < s := hs
  simp only [kap, ff]
  rw [mul_div_cancel_left₀ _ hT.ne', ← mul_assoc, ← mul_assoc, ← mul_assoc, ← mul_assoc, ← mul_assoc]
  congr 1
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have e1 : l + T * s = T * (s * (1 + l / T / s)) := by field_simp; ring
  have e2 : (0 : ℝ) < 1 + l / T / s := by positivity
  have e3 : T ^ (-5 / 2 : ℝ) = T ^ (1 : ℝ) * T ^ (-2 : ℝ) * T ^ (-3 / 2 : ℝ) := by
    rw [← Real.rpow_add hT, ← Real.rpow_add hT]; norm_num
  have e4 : s ^ (-2 : ℝ) = s⁻¹ * s ^ (-1 : ℝ) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hs]; norm_num
  rw [e1, Real.mul_rpow hT.le (by positivity), Real.mul_rpow hs.le e2.le, e3, e4, Real.rpow_one]
  ring

/-- The masses of (C1) in terms of the profile. -/
theorem product_profile (hf : Measurable f) (hs : f =ᵐ[mm] fun x => ENNReal.ofReal (x ^ (-3 / 2 : ℝ)) * f x⁻¹)
    (h : ∀ᵐ p ∂volume.restrict S41.quadrant, n1 p.1 p.2 = ENNReal.ofReal (p.2 ^ (-3 / 2 : ℝ)) * f (p.1 / p.2)) :
    ∀ᵐ p ∂volume.restrict S41.quadrant, ∫⁻ T in Ioi 0, n1 p.1 T * n1 p.2 T =
      ENNReal.ofReal (p.2 ^ (-2 : ℝ)) * cv f (fh f) (p.1 / p.2) := by
  rw [quad_eq] at h
  have h1 := Measure.ae_ae_of_ae_prod h
  have h2 : ∀ᵐ p ∂volume.restrict S41.quadrant, ∀ᵐ T ∂volume.restrict (Ioi (0 : ℝ)),
      n1 p.1 T = ENNReal.ofReal (T ^ (-3 / 2 : ℝ)) * f (p.1 / T) := by
    rw [quad_eq]; exact Measure.quasiMeasurePreserving_fst.ae h1
  have h3 : ∀ᵐ p ∂volume.restrict S41.quadrant, ∀ᵐ T ∂volume.restrict (Ioi (0 : ℝ)),
      n1 p.2 T = ENNReal.ofReal (T ^ (-3 / 2 : ℝ)) * f (p.2 / T) := by
    rw [quad_eq]; exact Measure.quasiMeasurePreserving_snd.ae h1
  filter_upwards [h2, h3, quad_pos] with p h4 h5 h0
  obtain ⟨x, y⟩ := p
  obtain ⟨hx, hy⟩ : 0 < x ∧ 0 < y := h0
  simp only at h4 h5 ⊢
  have hk : Measurable fun s => f (x / y / s) * fh f s := (hf.comp (by fun_prop)).mul (fh_meas hf)
  rw [lintegral_congr_ae (g := fun T => ENNReal.ofReal (T ^ (-3 / 2 : ℝ)) * f (x / T) * (ENNReal.ofReal (T ^ (-3 / 2 : ℝ)) * f (y / T)))
    (by filter_upwards [h4, h5] with T a b; rw [a, b]), lint_Ioi_scale hy, cv, lint_mm hk,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_mm_iff.1 hs, ae_restrict_mem measurableSet_Ioi] with s h6 hs
  have hs : 0 < s := hs
  rw [fh, h6, show y / (y * s) = s⁻¹ by field_simp, show x / (y * s) = x / y / s by field_simp]
  have e : ENNReal.ofReal y * (ENNReal.ofReal ((y * s) ^ (-3 / 2 : ℝ)) * ENNReal.ofReal ((y * s) ^ (-3 / 2 : ℝ))) =
      ENNReal.ofReal (y ^ (-2 : ℝ)) * (ENNReal.ofReal s⁻¹ * (ENNReal.ofReal (s ^ (-1 / 2 : ℝ)) * ENNReal.ofReal (s ^ (-3 / 2 : ℝ)))) := by
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have e3 : y ^ (-2 : ℝ) = y ^ (1 : ℝ) * (y ^ (-3 / 2 : ℝ) * y ^ (-3 / 2 : ℝ)) := by
      rw [← Real.rpow_add hy, ← Real.rpow_add hy]; norm_num
    have e4 : s⁻¹ * (s ^ (-1 / 2 : ℝ) * s ^ (-3 / 2 : ℝ)) = s ^ (-3 / 2 : ℝ) * s ^ (-3 / 2 : ℝ) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hs, ← Real.rpow_add hs, ← Real.rpow_add hs]; norm_num
    rw [e4, e3, Real.mul_rpow hy.le hs.le, Real.rpow_one]; ring
  calc _ = ENNReal.ofReal y * (ENNReal.ofReal ((y * s) ^ (-3 / 2 : ℝ)) * ENNReal.ofReal ((y * s) ^ (-3 / 2 : ℝ))) * (f (x / y / s) * f s⁻¹) := by ring
    _ = _ := by rw [e]; ring

/-- `∫ g dx < ∞`. -/
theorem gg_finite (hM : S42.Masses n1 n3 c) (hf : Measurable f)
    (h : ∀ᵐ p ∂volume.restrict S41.quadrant, n1 p.1 p.2 = ENNReal.ofReal (p.2 ^ (-3 / 2 : ℝ)) * f (p.1 / p.2)) :
    ∫⁻ x, ENNReal.ofReal (x ^ (1 : ℝ)) * gg c f x ∂mm ≠ ⊤ := by
  have hg : Measurable (gg c f) := gg_meas hf
  have h1 := (EE_LL hM (α := 0) (β := 1) le_rfl zero_le_one (by norm_num)).2.1
  have h2 : EE n3 0 1 = ∫⁻ p in S41.quadrant, ENNReal.ofReal (1 - Real.exp (-p.1)) *
      (ENNReal.ofReal (p.1 ^ (-5 / 2 : ℝ)) * gg c f (p.2 / p.1)) := by
    rw [← lint_quad_swap (by fun_prop), EE]
    refine lintegral_congr_ae ?_
    filter_upwards [n3_profile hM hf h] with p hp
    rw [hp]; simp
  rw [h2, lint_quad (by fun_prop)] at h1
  have h3 := (ae_lt_top (Measurable.lintegral_prod_right' (f := fun p : ℝ × ℝ => ENNReal.ofReal (1 - Real.exp (-p.1)) *
      (ENNReal.ofReal (p.1 ^ (-5 / 2 : ℝ)) * gg c f (p.2 / p.1))) (by fun_prop)) h1).and (ae_restrict_mem measurableSet_Ioi)
  have : (ae (volume.restrict (Ioi (0 : ℝ)))).NeBot := ae_neBot.2 (by simp [Measure.restrict_eq_zero])
  obtain ⟨T, h4, hT⟩ := h3.exists
  have hT : 0 < T := hT
  simp only at h4
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lint_Ioi_scale hT] at h4
  have e : ∀ x : ℝ, T * x / T = x := fun x => by field_simp
  simp_rw [e] at h4
  have e2 : ∫⁻ x, ENNReal.ofReal (x ^ (1 : ℝ)) * gg c f x ∂mm = ∫⁻ x in Ioi 0, gg c f x := by
    rw [lint_mm (by fun_prop)]
    refine setLIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    have hx : 0 < x := hx
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), Real.rpow_one, inv_mul_cancel₀ hx.ne', ENNReal.ofReal_one, one_mul]
  rw [e2]
  intro ht
  rw [ht] at h4
  have p1 : ENNReal.ofReal T ≠ 0 := by simpa using hT
  have p2 : ENNReal.ofReal (T ^ (-5 / 2 : ℝ)) ≠ 0 := by simpa using Real.rpow_pos_of_pos hT _
  have p3 : ENNReal.ofReal (1 - Real.exp (-T)) ≠ 0 := by simpa using hT
  rw [ENNReal.mul_top p1, ENNReal.mul_top p2, ENNReal.mul_top p3] at h4
  exact lt_irrefl _ h4

/-- `∫ f dx/x < ∞`. -/
theorem f_finite (hM : S42.Masses n1 n3 c) (hf : Measurable f)
    (h : ∀ᵐ p ∂volume.restrict S41.quadrant, n1 p.1 p.2 = ENNReal.ofReal (p.2 ^ (-3 / 2 : ℝ)) * f (p.1 / p.2)) :
    ∫⁻ x, f x ∂mm ≠ ⊤ := by
  have h1 := gg_finite hM hf h
  simp_rw [gg, mul_left_comm _ (ENNReal.ofReal c)] at h1
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, cv_moment kap_meas (ff_meas hf)] at h1
  have e : ∫⁻ x, ENNReal.ofReal (x ^ (1 : ℝ)) * ff f x ∂mm = ∫⁻ x, f x ∂mm := by
    refine lintegral_congr_ae ?_
    filter_upwards [ae_pos] with x hx
    rw [ff, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add hx]; simp
  rw [e] at h1
  intro ht
  have p1 : ENNReal.ofReal c ≠ 0 := by simpa using hM.pos
  have p2 : ∫⁻ x, ENNReal.ofReal (x ^ (1 : ℝ)) * kap x ∂mm ≠ 0 := by
    intro h00
    have h0 := (lintegral_eq_zero_iff (f := fun x => ENNReal.ofReal (x ^ (1 : ℝ)) * kap x)
      ((by fun_prop : Measurable fun x : ℝ => ENNReal.ofReal (x ^ (1 : ℝ))).mul kap_meas)).1 h00
    have hb : (ae (volume.restrict (Ioi (0 : ℝ)))).NeBot := ae_neBot.2 (by simp [Measure.restrict_eq_zero])
    have : (ae mm).NeBot := ae_neBot.2 fun h => by
      obtain ⟨_, hF⟩ := (ae_mm_iff (P := fun _ => False).1 (by simp [h])).exists
      exact hF
    obtain ⟨x, hx, hx0⟩ := (h0.and ae_pos).exists
    have q1 : ENNReal.ofReal (x ^ (1 : ℝ)) ≠ 0 := by simpa using hx0
    have q2 : kap x ≠ 0 := (ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos (by linarith : 0 < 1 + x) _)).ne'
    exact mul_ne_zero q1 q2 hx
  rw [ht, ENNReal.mul_top p2, ENNReal.mul_top p1] at h1
  exact h1 rfl

end

end CriticalFK.P453
