import CriticalFK.P454Exponent

/-! P454, step 13: the exponent of `n₃` is `F`; symmetry and scaling of `n₃`. -/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal
namespace CriticalFK.P454

lemma sub_l {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g : α → ℝ} (hg : Measurable g)
    (h : ∀ᵐ x ∂μ, 0 ≤ g x ∧ g x ≤ f x) (fin : ∫⁻ x, ENNReal.ofReal (g x) ∂μ ≠ ⊤) :
    ∫⁻ x, ENNReal.ofReal (f x - g x) ∂μ = ∫⁻ x, ENNReal.ofReal (f x) ∂μ - ∫⁻ x, ENNReal.ofReal (g x) ∂μ := by
  rw [← lintegral_sub hg.ennreal_ofReal fin (h.mono fun x hx => ENNReal.ofReal_le_ofReal hx.2)]
  exact lintegral_congr_ae (h.mono fun x hx => ENNReal.ofReal_sub _ hx.1)

/-- The first integral, over `a`. -/
lemma first_int {a b x m y : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hx : 0 < x) (hy : 0 < y) :
    ∫⁻ s, uw a b (s, y) * ENNReal.ofReal (x * Real.exp (-((s + m) * x))) ∂nu =
      ENNReal.ofReal (Real.exp (-(x * m + 0 * y)) - x / (x + a) * Real.exp (-(x * m + b * y))) := by
  have e : ∀ s : ℝ, uw a b (s, y) * ENNReal.ofReal (x * Real.exp (-((s + m) * x))) =
      ENNReal.ofReal (x * Real.exp (-(x * m)) * Real.exp (-(x * s)) -
        x * Real.exp (-(x * m + b * y)) * Real.exp (-((x + a) * s))) := by
    intro s
    unfold uw
    rw [← ENNReal.ofReal_mul' (by positivity)]
    congr 1
    have h1 : Real.exp (-((s + m) * x)) = Real.exp (-(x * m)) * Real.exp (-(x * s)) := by
      rw [← Real.exp_add]; congr 1; ring
    have h2 : Real.exp (-(x * m + b * y)) * Real.exp (-((x + a) * s)) =
        Real.exp (-(a * s + b * y)) * (Real.exp (-(x * m)) * Real.exp (-(x * s))) := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
    rw [h1, mul_assoc x (Real.exp (-(x * m + b * y))), h2]; ring
  have i1 (c d : ℝ) (hc : 0 ≤ c) (hd : 0 < d) : ∫⁻ s, ENNReal.ofReal (c * Real.exp (-(d * s))) ∂nu = ENNReal.ofReal (c * d⁻¹) := by
    simp only [ENNReal.ofReal_mul hc]
    rw [lintegral_const_mul _ (by fun_prop), lexp hd]
  simp only [e]
  rw [sub_l (by fun_prop) ?_ (by rw [i1 _ _ (by positivity) (by linarith)]; exact ENNReal.ofReal_ne_top),
    i1 _ _ (by positivity) hx, i1 _ _ (by positivity) (by linarith), ← ENNReal.ofReal_sub _ (by positivity)]
  · congr 1
    simp only [zero_mul, add_zero]; field_simp
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hs : 0 < s := hs
    refine ⟨by positivity, ?_⟩
    rw [mul_assoc, mul_assoc]
    refine mul_le_mul_of_nonneg_left (mul_le_mul (Real.exp_le_exp.2 ?_) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le
      (Real.exp_pos _).le) hx.le
    · have := mul_nonneg hb hy.le; linarith
    · have := mul_nonneg ha hs.le; linarith

section
variable {n : ℝ × ℝ → ℝ≥0∞} (hn : Measurable n)
include hn

lemma n3_meas : Measurable (n3of n) := by
  unfold n3of
  refine Measurable.const_mul ?_ _
  refine Measurable.lintegral_prod_right' (f := fun q : (ℝ × ℝ) × ℝ =>
    ENNReal.ofReal ((q.1.1 + q.2) ^ (-2 : ℝ)) * n (q.2, q.1.2)) ?_
  exact (Measurable.ennreal_ofReal ((by fun_prop : Measurable fun q : (ℝ × ℝ) × ℝ => q.1.1 + q.2).pow_const _)).mul
    (hn.comp (by fun_prop))

variable (H : ∀ a b, 0 ≤ a → 1 ≤ b → ∫⁻ p, ew a b p * n p ∂qu = ENNReal.ofReal (F a b)⁻¹)
include H

/-- **The exponent of `n₃`.** -/
theorem n3_exponent {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : 0 < a + b) :
    ∫⁻ s, ∫⁻ y, uw a b (s, y) * n3of n (s, y) ∂nu ∂nu = ENNReal.ofReal (F a b) := by
  let T : ℝ × ℝ × ℝ × ℝ → ℝ≥0∞ := fun p => uw a b (p.1, p.2.1) *
    (ENNReal.ofReal Real.pi⁻¹ * (ENNReal.ofReal (p.2.2.2 * Real.exp (-((p.1 + p.2.2.1) * p.2.2.2))) * n (p.2.2.1, p.2.1)))
  have hT : Measurable T := by
    refine ((uw_meas a b).comp (by fun_prop)).mul (Measurable.const_mul (Measurable.mul (by fun_prop) (hn.comp (by fun_prop))) _)
  have aex : ∀ᵐ x ∂nu, 0 < x := ae_restrict_mem measurableSet_Ioi
  have h1 : ∫⁻ s, ∫⁻ y, uw a b (s, y) * n3of n (s, y) ∂nu ∂nu = ∫⁻ s, ∫⁻ y, ∫⁻ m, ∫⁻ x, T (s, y, m, x) ∂nu ∂nu ∂nu ∂nu := by
    refine lintegral_congr_ae (aex.mono fun s hs => lintegral_congr_ae (aex.mono fun y hy => ?_))
    have m1 : Measurable fun m : ℝ => ENNReal.ofReal ((s + m) ^ (-2 : ℝ)) * n (m, y) :=
      (Measurable.ennreal_ofReal ((by fun_prop : Measurable fun m : ℝ => s + m).pow_const _)).mul (hn.comp (by fun_prop))
    simp only [n3of, T]
    rw [← lintegral_const_mul _ m1, ← lintegral_const_mul _ (m1.const_mul _)]
    refine lintegral_congr_ae (aex.mono fun m hm => ?_)
    have hsm : 0 < s + m := add_pos hs hm
    dsimp only
    rw [← gamma2 hsm, lintegral_const_mul _ (by fun_prop), lintegral_const_mul _ (by fun_prop),
      lintegral_mul_const _ (by fun_prop)]
  rw [h1, rev4 hT]
  let P := qu.withDensity n
  have hP (f : ℝ × ℝ → ℝ≥0∞) (hf : Measurable f) : ∫⁻ q, f q * n q ∂qu = ∫⁻ q, f q ∂P := by
    rw [lintegral_withDensity_eq_lintegral_mul _ hn hf]; refine lintegral_congr fun q => ?_
    simp only [Pi.mul_apply, mul_comm]
  have h2 : ∀ x > 0, ∫⁻ q, ∫⁻ s, T (s, q.2, q.1, x) ∂nu ∂qu = ENNReal.ofReal Real.pi⁻¹ * ENNReal.ofReal (B a b x) := by
    intro x hx
    have e1 : ∫⁻ q, ∫⁻ s, T (s, q.2, q.1, x) ∂nu ∂qu = ∫⁻ q, ENNReal.ofReal Real.pi⁻¹ *
        (ENNReal.ofReal (Real.exp (-(x * q.1 + 0 * q.2)) - x / (x + a) * Real.exp (-(x * q.1 + b * q.2))) * n q) ∂qu := by
      refine lintegral_congr_ae (qu_pos.mono fun q hq => ?_)
      dsimp only
      have m3 : Measurable fun s : ℝ => uw a b (s, q.2) * ENNReal.ofReal (x * Real.exp (-((s + q.1) * x))) :=
        ((uw_meas a b).comp (by fun_prop : Measurable fun s : ℝ => (s, q.2))).mul (by fun_prop)
      rw [← first_int ha hb hx hq.2, ← lintegral_mul_const _ m3, ← lintegral_const_mul _ (m3.mul_const _)]
      refine lintegral_congr fun s => ?_
      simp only [T]; ring
    have hq : 0 ≤ x / (x + a) := by positivity
    have hq1 : x / (x + a) ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
    have l1 : ∫⁻ q, ENNReal.ofReal (Real.exp (-(x * q.1 + 0 * q.2))) ∂P = ENNReal.ofReal (√x)⁻¹ := by
      rw [← hP _ (by fun_prop), ← F_zero_right hx]; exact lap_all hn H hx.le le_rfl (by linarith)
    have l2 : ∫⁻ q, ENNReal.ofReal (x / (x + a) * Real.exp (-(x * q.1 + b * q.2))) ∂P =
        ENNReal.ofReal (x / (x + a) * (F x b)⁻¹) := by
      simp only [ENNReal.ofReal_mul hq]
      rw [lintegral_const_mul _ (by fun_prop), ← hP _ (by fun_prop)]
      congr 1; exact lap_all hn H hx.le hb (by linarith)
    have m4 : Measurable fun q : ℝ × ℝ => ENNReal.ofReal (Real.exp (-(x * q.1 + 0 * q.2)) -
        x / (x + a) * Real.exp (-(x * q.1 + b * q.2))) * n q := Measurable.mul (by fun_prop) hn
    rw [e1, lintegral_const_mul _ m4]
    congr 1
    rw [hP _ (by fun_prop), sub_l (by fun_prop) ?_ (by rw [l2]; exact ENNReal.ofReal_ne_top), l1, l2,
      ← ENNReal.ofReal_sub _ (mul_nonneg hq (inv_nonneg.2 (F_pos _ _).le))]
    · congr 1; unfold B; rw [one_div, div_mul_eq_div_div, div_eq_mul_inv (x / (x + a))]
    · refine (withDensity_absolutelyContinuous _ _).ae_le (qu_pos.mono fun q hq' => ⟨by positivity, ?_⟩)
      have h3 : Real.exp (-(x * q.1 + b * q.2)) ≤ Real.exp (-(x * q.1 + 0 * q.2)) := by
        refine Real.exp_le_exp.2 ?_
        have := mul_nonneg hb hq'.2.le; linarith
      exact (mul_le_of_le_one_left (Real.exp_pos _).le hq1).trans h3
  rw [lintegral_congr_ae (aex.mono h2), lintegral_const_mul _ (B_meas a b).ennreal_ofReal, B_lint ha hb h,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1; field_simp

end

/-- **Uniqueness by the exponent.** -/
theorem exp_uniq {f g : ℝ × ℝ → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) {Φ : ℝ → ℝ → ℝ}
    (h1 : ∀ a b, 0 ≤ a → 0 ≤ b → 0 < a + b → ∫⁻ p, uw a b p * f p ∂qu = ENNReal.ofReal (Φ a b))
    (h2 : ∀ a b, 0 ≤ a → 0 ≤ b → 0 < a + b → ∫⁻ p, uw a b p * g p ∂qu = ENNReal.ofReal (Φ a b)) : f =ᵐ[qu] g := by
  have key (i j : ℕ) (p : ℝ × ℝ) (hp : 0 < p.1 ∧ 0 < p.2) :
      uw i j p + ew i j p * uw 1 1 p = uw ((i : ℝ) + 1) ((j : ℝ) + 1) p := by
    have p1 := hp.1.le
    have p2 := hp.2.le
    have h3 : Real.exp (-(i * p.1 + j * p.2)) ≤ 1 := Real.exp_le_one_iff.2 (by
      have : 0 ≤ (i : ℝ) * p.1 + j * p.2 := by positivity
      linarith)
    have h4 : Real.exp (-(1 * p.1 + 1 * p.2)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    unfold uw ew
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_add (by linarith)
      (mul_nonneg (Real.exp_pos _).le (by linarith)), mul_sub, ← Real.exp_add, mul_one]
    congr 1
    have : -((i : ℝ) * p.1 + j * p.2) + -(1 * p.1 + 1 * p.2) = -(((i : ℝ) + 1) * p.1 + ((j : ℝ) + 1) * p.2) := by ring
    rw [this]; ring
  have low (f : ℝ × ℝ → ℝ≥0∞) (hf : Measurable f)
      (h1 : ∀ a b, 0 ≤ a → 0 ≤ b → 0 < a + b → ∫⁻ p, uw a b p * f p ∂qu = ENNReal.ofReal (Φ a b)) (i j : ℕ) :
      (if i + j = 0 then 0 else ENNReal.ofReal (Φ i j)) + ∫⁻ p, ew i j p * (uw 1 1 p * f p) ∂qu =
        ENNReal.ofReal (Φ ((i : ℝ) + 1) ((j : ℝ) + 1)) := by
    have e : (if i + j = 0 then 0 else ENNReal.ofReal (Φ i j)) = ∫⁻ p, uw i j p * f p ∂qu := by
      split_ifs with h0
      · obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 0 := by omega
        simp [uw]
      · refine (h1 i j (Nat.cast_nonneg _) (Nat.cast_nonneg _) ?_).symm
        have : 0 < i + j := by omega
        exact_mod_cast this
    have m5 : Measurable fun p => uw i j p * f p := (uw_meas _ _).mul hf
    rw [e, ← lintegral_add_left m5, ← h1 _ _ (by positivity) (by positivity) (by positivity)]
    refine lintegral_congr_ae (qu_pos.mono fun p hp => ?_)
    dsimp only
    rw [← key i j p hp]; ring
  have ne (i j : ℕ) : (if i + j = 0 then 0 else ENNReal.ofReal (Φ i j)) ≠ ⊤ := by
    split_ifs <;> simp
  have h3 := dens_uniq ((uw_meas 1 1).mul hf) ((uw_meas 1 1).mul hg) 0 0 (by
    have := low f hf h1 0 0
    simp only [Nat.cast_zero, zero_add, add_zero, ite_true] at this
    simp only [Pi.mul_apply]
    rw [this]; exact ENNReal.ofReal_ne_top) fun i j => by
      simp only [zero_add, Pi.mul_apply]
      exact (ENNReal.add_right_inj (ne i j)).1 ((low f hf h1 i j).trans (low g hg h2 i j).symm)
  filter_upwards [h3, qu_pos] with p h4 hp
  simp only [Pi.mul_apply] at h4
  refine (ENNReal.mul_right_inj ?_ ENNReal.ofReal_ne_top).1 h4
  have : Real.exp (-(1 * p.1 + 1 * p.2)) < 1 := Real.exp_lt_one_iff.2 (by linarith [hp.1, hp.2])
  simpa using this

end CriticalFK.P454
