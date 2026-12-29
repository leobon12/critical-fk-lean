import CriticalFK.S42Statements

/-!
# P451, first part: integrals of one variable; the exponent, its symmetry and scaling

Plan of `S42.Q10_exponent` (`P451Key`, `P451Exponent`):

With `μ` = Lebesgue measure on `(0,∞)`:
* `key`: `Φ(β,α) = X(α) + c ∫ β/(x+β) · 1/Φ(x,α) dx`, `X(α) = ∫∫ (1 - e^{-αb}) n₃`, from (C2) and Tonelli;
* scaling of `n₃` gives the degree 1/2, the symmetry of `n₃` that of `Φ`;
* at `α = 0`, `β = 1`, `key` reads `A = πc/A`, `A = Φ(1,0)`: `Q10_growth` is not needed.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace CriticalFK.P451

/-- Lebesgue measure on `(0,∞)`. -/
abbrev mu : Measure ℝ := volume.restrict (Ioi 0)

theorem mu_prod : mu.prod mu = (volume : Measure (ℝ × ℝ)).restrict S41.quadrant := by
  rw [Measure.prod_restrict]; rfl

theorem ae_mu : ∀ᵐ x ∂mu, 0 < x := ae_restrict_mem measurableSet_Ioi

theorem ae_ae {p : ℝ × ℝ → Prop} (h : ∀ᵐ z ∂volume.restrict S41.quadrant, p z) :
    ∀ᵐ a ∂mu, ∀ᵐ b ∂mu, p (a, b) := by
  rw [← mu_prod] at h
  exact Measure.ae_ae_of_ae_prod h

/-! ## Integrals of one variable -/

theorem lint_exp {r : ℝ} (hr : 0 < r) :
    Integrable (fun a => Real.exp (-(r * a))) mu ∧ ∫ a, Real.exp (-(r * a)) ∂mu = r⁻¹ := by
  have h := integral_exp_mul_Ioi (neg_lt_zero.2 hr) 0
  have h2 := integrableOn_exp_mul_Ioi (neg_lt_zero.2 hr) 0
  simp only [neg_mul, mul_zero, Real.exp_zero, neg_div_neg_eq, one_div] at h h2
  exact ⟨h2, h⟩

theorem lint_sq {s : ℝ} (hs : 0 < s) :
    ∫⁻ x, ENNReal.ofReal (x * Real.exp (-(x * s))) ∂mu = ENNReal.ofReal (s ^ (-2 : ℝ)) := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 2) (r := s) (by norm_num) hs
  have e : ∀ x : ℝ, x ^ ((2 : ℝ) - 1) * Real.exp (-(s * x)) = x * Real.exp (-(x * s)) := by
    intro x
    rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, mul_comm s x]
  have g : (1 / s) ^ (2 : ℝ) * Real.Gamma 2 = s ^ (-2 : ℝ) := by
    rw [Real.Gamma_two, mul_one, one_div, Real.inv_rpow hs.le, Real.rpow_neg hs.le]
  simp only [e] at h
  rw [g] at h
  have hp : 0 < s ^ (-2 : ℝ) := Real.rpow_pos_of_pos hs _
  have hi : Integrable (fun x => x * Real.exp (-(x * s))) mu := by
    by_contra hn
    rw [integral_undef hn] at h
    exact hp.ne h
  rw [← ofReal_integral_eq_lintegral_ofReal hi ?_, h]
  filter_upwards [ae_mu] with x hx
  exact mul_nonneg hx.le (Real.exp_pos _).le

theorem lint_frac {x β : ℝ} (hx : 0 < x) (hβ : 0 < β) :
    ∫⁻ a, ENNReal.ofReal (1 - Real.exp (-(β * a))) * ENNReal.ofReal (x * Real.exp (-(x * a))) ∂mu =
      ENNReal.ofReal (β / (x + β)) := by
  obtain ⟨i1, e1⟩ := lint_exp hx
  obtain ⟨i2, e2⟩ := lint_exp (add_pos hx hβ)
  have e : ∀ a : ℝ, (1 - Real.exp (-(β * a))) * (x * Real.exp (-(x * a))) =
      x * Real.exp (-(x * a)) - x * Real.exp (-((x + β) * a)) := by
    intro a
    rw [show -((x + β) * a) = -(β * a) + -(x * a) by ring, Real.exp_add]; ring
  have h0 : ∀ a : ℝ, 0 < a → 0 ≤ 1 - Real.exp (-(β * a)) := by
    intro a ha
    have : Real.exp (-(β * a)) ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))
    linarith
  calc _ = ∫⁻ a, ENNReal.ofReal (x * Real.exp (-(x * a)) - x * Real.exp (-((x + β) * a))) ∂mu := by
        refine lintegral_congr_ae ?_
        filter_upwards [ae_mu] with a ha
        rw [← ENNReal.ofReal_mul (h0 a ha), e]
    _ = _ := by
        have i3 : Integrable (fun a => x * Real.exp (-(x * a)) - x * Real.exp (-((x + β) * a))) mu :=
          (i1.const_mul x).sub (i2.const_mul x)
        rw [← ofReal_integral_eq_lintegral_ofReal i3,
          integral_sub (i1.const_mul x) (i2.const_mul x), integral_const_mul, integral_const_mul, e1, e2]
        · congr 1
          field_simp
          ring
        · filter_upwards [ae_mu] with a ha
          simp only [Pi.zero_apply]
          rw [← e]
          exact mul_nonneg (h0 a ha) (by positivity)

/-- `∫ (1 - e^{-βa}) (a+m)^{-2} da = ∫ β/(x+β) e^{-xm} dx`. -/
theorem lint_kernel {β m : ℝ} (hβ : 0 < β) (hm : 0 < m) :
    ∫⁻ a, ENNReal.ofReal (1 - Real.exp (-(β * a))) * ENNReal.ofReal ((a + m) ^ (-2 : ℝ)) ∂mu =
      ∫⁻ x, ENNReal.ofReal (β / (x + β)) * ENNReal.ofReal (Real.exp (-(x * m))) ∂mu := by
  calc _ = ∫⁻ a, ∫⁻ x, ENNReal.ofReal (1 - Real.exp (-(β * a))) *
          ENNReal.ofReal (x * Real.exp (-(x * (a + m)))) ∂mu ∂mu := by
        refine lintegral_congr_ae ?_
        filter_upwards [ae_mu] with a ha
        rw [lintegral_const_mul _ (by fun_prop), lint_sq (add_pos ha hm)]
    _ = ∫⁻ x, ∫⁻ a, ENNReal.ofReal (1 - Real.exp (-(β * a))) *
          ENNReal.ofReal (x * Real.exp (-(x * (a + m)))) ∂mu ∂mu :=
        lintegral_lintegral_swap (by fun_prop)
    _ = _ := by
        refine lintegral_congr_ae ?_
        filter_upwards [ae_mu] with x hx
        rw [← lint_frac hx hβ, ← lintegral_mul_const _ (by fun_prop)]
        refine lintegral_congr fun a => ?_
        have e : x * Real.exp (-(x * (a + m))) = x * Real.exp (-(x * a)) * Real.exp (-(x * m)) := by
          rw [mul_assoc, ← Real.exp_add]
          congr 2
          ring
        rw [e, ENNReal.ofReal_mul (mul_nonneg hx.le (Real.exp_pos _).le), mul_assoc]

/-- `∫ dx / ((x+1) √x) = π` (antiderivative `2 arctan √x`). -/
theorem lint_pi : Integrable (fun x : ℝ => 1 / ((x + 1) * √x)) mu ∧
    ∫ x, 1 / ((x + 1) * √x) ∂mu = Real.pi := by
  have hd : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt (fun x : ℝ => 2 * Real.arctan (√x)) (1 / ((x + 1) * √x)) x := by
    intro x hx
    have hx0 : 0 < x := hx
    have hsx : 0 < √x := Real.sqrt_pos.2 hx0
    refine (((Real.hasDerivAt_sqrt hx0.ne').arctan).const_mul 2).congr_deriv ?_
    rw [Real.sq_sqrt hx0.le]
    have : 0 < 1 + x := by linarith
    field_simp
    ring
  have hc : ContinuousWithinAt (fun x : ℝ => 2 * Real.arctan (√x)) (Ici 0) 0 :=
    (continuous_const.mul (Real.continuous_arctan.comp Real.continuous_sqrt)).continuousWithinAt
  have hn : ∀ x ∈ Ioi (0 : ℝ), 0 ≤ 1 / ((x + 1) * √x) := by
    intro x hx
    have hx0 : 0 < x := hx
    positivity
  have ht : Tendsto (fun x : ℝ => 2 * Real.arctan (√x)) atTop (𝓝 (2 * (Real.pi / 2))) :=
    ((tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atTop).comp
      Real.tendsto_sqrt_atTop).const_mul _
  refine ⟨integrableOn_Ioi_deriv_of_nonneg hc hd hn ht, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg hc hd hn ht]
  simp only [Real.sqrt_zero, Real.arctan_zero, mul_zero, sub_zero]
  ring

theorem lint_scale {t : ℝ} (ht : 0 < t) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ a, f (t * a) ∂mu = ENNReal.ofReal t⁻¹ * ∫⁻ a, f a ∂mu := by
  have h1 : Measure.map (t * ·) mu = ENNReal.ofReal t⁻¹ • mu := by
    have h := Real.map_volume_mul_left ht.ne'
    have e : (t * ·) ⁻¹' (Ioi (0 : ℝ)) = Ioi 0 := by
      ext x; simp [ht]
    rw [mu, ← e, ← Measure.restrict_map (measurable_const_mul t) measurableSet_Ioi, h, e,
      Measure.restrict_smul, abs_of_pos (inv_pos.2 ht)]
  rw [← lintegral_map (f := f) hf (measurable_const_mul t), h1, lintegral_smul_measure, smul_eq_mul]

/-! ## The exponent -/

variable {n1 n3 : ℝ → ℝ → ℝ≥0∞} {c : ℝ}

/-- `∫∫ (1 - e^{-αa-βb}) n₃(a,b)`. -/
def up (n3 : ℝ → ℝ → ℝ≥0∞) (α β : ℝ) : ℝ≥0∞ :=
  ∫⁻ a, ∫⁻ b, ENNReal.ofReal (1 - Real.exp (-(α * a + β * b))) * n3 a b ∂mu ∂mu

/-- The exponent. -/
def Phi (n3 : ℝ → ℝ → ℝ≥0∞) (α β : ℝ) : ℝ := (up n3 α β).toReal

theorem Phi_meas (h3 : Measurable fun p : ℝ × ℝ => n3 p.1 p.2) :
    Measurable fun p : ℝ × ℝ => Phi n3 p.1 p.2 := by
  refine Measurable.ennreal_toReal ?_
  unfold up
  have hn : Measurable fun q : ((ℝ × ℝ) × ℝ) × ℝ => n3 q.1.2 q.2 :=
    h3.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
  have hm : Measurable fun q : ((ℝ × ℝ) × ℝ) × ℝ =>
      ENNReal.ofReal (1 - Real.exp (-(q.1.1.1 * q.1.2 + q.1.1.2 * q.2))) * n3 q.1.2 q.2 :=
    Measurable.mul (by fun_prop) hn
  exact (hm.lintegral_prod_right' (ν := mu)).lintegral_prod_right' (ν := mu)

theorem hasExp (h : S42.Masses n1 n3 c) {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hs : 0 < α + β) :
    S42.HasExponent n1 n3 α β (Phi n3 α β) := by
  obtain ⟨Ψ, h0, h1, h2⟩ := h.exponent α β hα hβ hs
  have e : Phi n3 α β = Ψ := by
    unfold Phi up
    rw [h1, ENNReal.toReal_ofReal h0.le]
  rw [e]
  exact ⟨h0, h1, h2⟩

theorem symm (h : S42.Masses n1 n3 c) (α β : ℝ) : Phi n3 α β = Phi n3 β α := by
  unfold Phi up
  congr 1
  have hm : Measurable fun q : ℝ × ℝ => ENNReal.ofReal (1 - Real.exp (-(α * q.1 + β * q.2))) * n3 q.1 q.2 :=
    Measurable.mul (by fun_prop) h.meas3
  rw [lintegral_lintegral_swap hm.aemeasurable]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_ae h.symm] with b hb
  refine lintegral_congr_ae ?_
  filter_upwards [hb] with a hab
  rw [hab, add_comm]

theorem homog (h : S42.Masses n1 n3 c) {t : ℝ} (ht : 0 < t) (α β : ℝ) :
    Phi n3 (t * α) (t * β) = √t * Phi n3 α β := by
  set g : ℝ × ℝ → ℝ≥0∞ := fun q => ENNReal.ofReal (1 - Real.exp (-(α * q.1 + β * q.2))) * n3 q.1 q.2 with hg
  have hm : Measurable g := Measurable.mul (by fun_prop) h.meas3
  have h1 : up n3 (t * α) (t * β) = ENNReal.ofReal (t ^ (5 / 2 : ℝ)) * ∫⁻ a, ∫⁻ b, g (t * a, t * b) ∂mu ∂mu := by
    unfold up
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_ae (h.scale t ht)] with a ha
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr_ae ?_
    filter_upwards [ha] with b hb
    simp only [hg]
    rw [hb, mul_left_comm, ← mul_assoc (ENNReal.ofReal (t ^ (5 / 2 : ℝ))),
      ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add ht]
    norm_num
    congr 3
    ring_nf
  have h2 : ∫⁻ a, ∫⁻ b, g (t * a, t * b) ∂mu ∂mu =
      ENNReal.ofReal t⁻¹ * (ENNReal.ofReal t⁻¹ * ∫⁻ a, ∫⁻ b, g (a, b) ∂mu ∂mu) := by
    have : ∀ a, ∫⁻ b, g (t * a, t * b) ∂mu = ENNReal.ofReal t⁻¹ * ∫⁻ b, g (t * a, b) ∂mu := fun a =>
      lint_scale ht (f := fun b => g (t * a, b)) (hm.comp measurable_prodMk_left)
    simp_rw [this]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lint_scale ht (f := fun a => ∫⁻ b, g (a, b) ∂mu) hm.lintegral_prod_right']
  have h3 : up n3 (t * α) (t * β) = ENNReal.ofReal (√t) * up n3 α β := by
    rw [h1, h2, ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 2
    rw [Real.sqrt_eq_rpow, show (1 / 2 : ℝ) = 5 / 2 + -1 + -1 by norm_num, Real.rpow_add ht, Real.rpow_add ht,
      Real.rpow_neg_one]
  unfold Phi
  rw [h3, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.sqrt_nonneg t)]

end CriticalFK.P451
