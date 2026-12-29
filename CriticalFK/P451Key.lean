import CriticalFK.P451Kernel

/-!
# P451, second part: (C2) in terms of the exponent (`key`), by Tonelli
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace CriticalFK.P451

variable {n1 n3 : ℝ → ℝ → ℝ≥0∞} {c : ℝ}

/-- Additivity of the double integral. -/
theorem add2 {F G H : ℝ → ℝ → ℝ≥0∞} (hF : Measurable fun p : ℝ × ℝ => F p.1 p.2)
    (e : ∀ a, 0 < a → ∀ b, 0 < b → H a b = F a b + G a b) :
    ∫⁻ a, ∫⁻ b, H a b ∂mu ∂mu = ∫⁻ a, ∫⁻ b, F a b ∂mu ∂mu + ∫⁻ a, ∫⁻ b, G a b ∂mu ∂mu := by
  have m1 : Measurable fun a => ∫⁻ b, F a b ∂mu := hF.lintegral_prod_right' (ν := mu)
  rw [← lintegral_add_left m1]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_mu] with a ha
  have m2 : Measurable (F a) := hF.comp measurable_prodMk_left
  rw [← lintegral_add_left m2]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_mu] with b hb
  exact e a ha b hb

theorem split_real {α β a b : ℝ} (hα : 0 ≤ α) (hβ : 0 < β) (ha : 0 < a) (hb : 0 < b) :
    ENNReal.ofReal (1 - Real.exp (-(β * a + α * b))) = ENNReal.ofReal (1 - Real.exp (-(0 * a + α * b))) +
      ENNReal.ofReal (1 - Real.exp (-(β * a))) * ENNReal.ofReal (Real.exp (-(α * b))) := by
  have e1 : Real.exp (-(β * a)) ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_pos hβ ha).le)
  have e2 : Real.exp (-(α * b)) ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hα hb.le))
  rw [zero_mul, zero_add, ← ENNReal.ofReal_mul (sub_nonneg.2 e1),
    ← ENNReal.ofReal_add (sub_nonneg.2 e2) (mul_nonneg (sub_nonneg.2 e1) (Real.exp_pos _).le)]
  congr 1
  rw [neg_add, Real.exp_add]
  ring

/-- `1 - e^{-βa-αb} = (1 - e^{-αb}) + (1 - e^{-βa}) e^{-αb}`, integrated. -/
theorem split (h3 : Measurable fun p : ℝ × ℝ => n3 p.1 p.2) {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 < β) :
    up n3 β α = up n3 0 α + ∫⁻ a, ∫⁻ b, ENNReal.ofReal (1 - Real.exp (-(β * a))) *
      ENNReal.ofReal (Real.exp (-(α * b))) * n3 a b ∂mu ∂mu :=
  add2 (F := fun a b => ENNReal.ofReal (1 - Real.exp (-(0 * a + α * b))) * n3 a b)
    (Measurable.mul (by fun_prop) h3) fun a ha b hb => by
      rw [split_real hα hβ ha hb, add_mul]

/-- Tonelli for three variables in the form which is needed. -/
theorem swap3 {f : ℝ → ℝ → ℝ → ℝ≥0∞} (M : Measurable fun q : (ℝ × ℝ) × ℝ => f q.1.1 q.1.2 q.2) :
    ∫⁻ a, ∫⁻ b, ∫⁻ m, f a b m ∂mu ∂mu ∂mu = ∫⁻ m, ∫⁻ b, ∫⁻ a, f a b m ∂mu ∂mu ∂mu := by
  have M1 : Measurable fun q : ℝ × ℝ => ∫⁻ m, f q.1 q.2 m ∂mu := M.lintegral_prod_right' (ν := mu)
  have M2 : ∀ b, Measurable fun q : ℝ × ℝ => f q.1 b q.2 := fun b =>
    M.comp ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)
  have M3 : Measurable fun q : ℝ × ℝ => ∫⁻ a, f a q.1 q.2 ∂mu := by
    have : Measurable fun q : (ℝ × ℝ) × ℝ => f q.2 q.1.1 q.1.2 :=
      M.comp ((measurable_snd.prodMk (measurable_fst.comp measurable_fst)).prodMk
        (measurable_snd.comp measurable_fst))
    exact this.lintegral_prod_right' (ν := mu)
  calc _ = ∫⁻ b, ∫⁻ a, ∫⁻ m, f a b m ∂mu ∂mu ∂mu := lintegral_lintegral_swap M1.aemeasurable
    _ = ∫⁻ b, ∫⁻ m, ∫⁻ a, f a b m ∂mu ∂mu ∂mu :=
        lintegral_congr fun b => lintegral_lintegral_swap (M2 b).aemeasurable
    _ = _ := lintegral_lintegral_swap M3.aemeasurable

/-- The kernel applied to a mass `g m b`. -/
theorem tonelli {g : ℝ → ℝ → ℝ≥0∞} (hg : Measurable fun p : ℝ × ℝ => g p.1 p.2) {β : ℝ} (hβ : 0 < β) :
    ∫⁻ a, ∫⁻ b, ∫⁻ m, ENNReal.ofReal (1 - Real.exp (-(β * a))) * ENNReal.ofReal ((a + m) ^ (-2 : ℝ)) *
        g m b ∂mu ∂mu ∂mu =
      ∫⁻ x, ∫⁻ m, ∫⁻ b, ENNReal.ofReal (β / (x + β)) * ENNReal.ofReal (Real.exp (-(x * m))) * g m b ∂mu ∂mu ∂mu := by
  have hg' : Measurable fun q : (ℝ × ℝ) × ℝ => g q.2 q.1.2 :=
    hg.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst))
  have hg2 : Measurable fun q : (ℝ × ℝ) × ℝ => g q.1.2 q.2 :=
    hg.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
  have hg3 : Measurable fun q : ℝ × ℝ => g q.2 q.1 := hg.comp measurable_swap
  calc _ = ∫⁻ m, ∫⁻ b, ∫⁻ a, ENNReal.ofReal (1 - Real.exp (-(β * a))) * ENNReal.ofReal ((a + m) ^ (-2 : ℝ)) *
          g m b ∂mu ∂mu ∂mu :=
        swap3 (f := fun a b m => ENNReal.ofReal (1 - Real.exp (-(β * a))) *
          ENNReal.ofReal ((a + m) ^ (-2 : ℝ)) * g m b) (Measurable.mul (by fun_prop) hg')
    _ = ∫⁻ m, ∫⁻ b, ∫⁻ x, ENNReal.ofReal (β / (x + β)) * ENNReal.ofReal (Real.exp (-(x * m))) *
          g m b ∂mu ∂mu ∂mu := by
        refine lintegral_congr_ae ?_
        filter_upwards [ae_mu] with m hm
        refine lintegral_congr fun b => ?_
        rw [lintegral_mul_const _ (by fun_prop), lintegral_mul_const _ (by fun_prop), lint_kernel hβ hm]
    _ = ∫⁻ x, ∫⁻ b, ∫⁻ m, ENNReal.ofReal (β / (x + β)) * ENNReal.ofReal (Real.exp (-(x * m))) *
          g m b ∂mu ∂mu ∂mu :=
        (swap3 (f := fun x b m => ENNReal.ofReal (β / (x + β)) * ENNReal.ofReal (Real.exp (-(x * m))) * g m b)
          (Measurable.mul (by fun_prop) hg')).symm
    _ = _ := by
        refine lintegral_congr fun x => ?_
        have : Measurable fun q : ℝ × ℝ =>
            ENNReal.ofReal (β / (x + β)) * ENNReal.ofReal (Real.exp (-(x * q.2))) * g q.2 q.1 :=
          Measurable.mul (by fun_prop) hg3
        exact lintegral_lintegral_swap this.aemeasurable

/-- (C2) in terms of the exponent, `α = 0` included. -/
theorem key (h : S42.Masses n1 n3 c) {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 < β) :
    ENNReal.ofReal (Phi n3 β α) = up n3 0 α +
      ENNReal.ofReal c * ∫⁻ x, ENNReal.ofReal (β * (1 / ((x + β) * Phi n3 x α))) ∂mu := by
  have hu : up n3 β α = ENNReal.ofReal (Phi n3 β α) := (hasExp h hβ.le hα (by linarith)).2.1
  rw [← hu, split h.meas3 hα hβ]
  congr 1
  have hg : Measurable fun p : ℝ × ℝ => ENNReal.ofReal (Real.exp (-(α * p.2))) * n1 p.1 p.2 :=
    Measurable.mul (by fun_prop) h.meas1
  calc _ = ∫⁻ a, ∫⁻ b, ENNReal.ofReal c * ∫⁻ m, ENNReal.ofReal (1 - Real.exp (-(β * a))) *
        ENNReal.ofReal ((a + m) ^ (-2 : ℝ)) * (ENNReal.ofReal (Real.exp (-(α * b))) * n1 m b) ∂mu ∂mu ∂mu := by
        refine lintegral_congr_ae ?_
        filter_upwards [ae_ae h.second] with a ha
        refine lintegral_congr_ae ?_
        filter_upwards [ha] with b hb
        rw [hb, mul_left_comm,
          ← lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)]
        congr 1
        refine lintegral_congr fun m => ?_
        ring
    _ = ENNReal.ofReal c * ∫⁻ a, ∫⁻ b, ∫⁻ m, ENNReal.ofReal (1 - Real.exp (-(β * a))) *
        ENNReal.ofReal ((a + m) ^ (-2 : ℝ)) * (ENNReal.ofReal (Real.exp (-(α * b))) * n1 m b) ∂mu ∂mu ∂mu := by
        simp_rw [lintegral_const_mul' _ _ (ENNReal.ofReal_ne_top (r := c))]
    _ = _ := by
        rw [tonelli (g := fun m b => ENNReal.ofReal (Real.exp (-(α * b))) * n1 m b) hg hβ]
        congr 1
        refine lintegral_congr_ae ?_
        filter_upwards [ae_mu] with x hx
        obtain ⟨p0, -, p2⟩ := hasExp h hx.le hα (by linarith)
        have e : β * (1 / ((x + β) * Phi n3 x α)) = β / (x + β) * (Phi n3 x α)⁻¹ := by
          rw [one_div, mul_inv, div_eq_mul_inv, mul_assoc]
        rw [e, ENNReal.ofReal_mul (div_pos hβ (add_pos hx hβ)).le, ← p2,
          ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_congr fun m => ?_
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_congr fun b => ?_
        rw [neg_add, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]
        ring

end CriticalFK.P451
