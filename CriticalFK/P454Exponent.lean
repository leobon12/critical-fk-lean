import CriticalFK.P454Uniq
import CriticalFK.P454Estar

/-! P454, step 12: a density `n` with the transform `1/F` for `b ≥ 1`: scaling, the transform everywhere, the measure
`n₃(a,b) = π⁻¹ ∫ (a+m)^{-2} n(m,b) dm` and its exponent `F`. -/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal
namespace CriticalFK.P454

/-- `1 - e^{-(αa+βb)}`. -/
def uw (a b : ℝ) (p : ℝ × ℝ) : ℝ≥0∞ := ENNReal.ofReal (1 - Real.exp (-(a * p.1 + b * p.2)))

lemma uw_meas (a b : ℝ) : Measurable (uw a b) := by unfold uw; fun_prop

lemma ewn_meas {n : ℝ × ℝ → ℝ≥0∞} (hn : Measurable n) (a b : ℝ) : Measurable fun p => ew a b p * n p :=
  (ew_meas a b).mul hn

/-- The second mass, by (C2). -/
def n3of (n : ℝ × ℝ → ℝ≥0∞) (p : ℝ × ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal Real.pi⁻¹ * ∫⁻ m in Ioi 0, ENNReal.ofReal ((p.1 + m) ^ (-2 : ℝ)) * n (m, p.2)

lemma F_div {t a b : ℝ} (ht : 0 < t) (ha : 0 ≤ a) (hb : 0 ≤ b) (h : 0 < a + b) : F a b = √t * F (a / t) (b / t) := by
  rw [← F_smul ht (by positivity) (by positivity) (by rw [← add_div]; positivity)]
  congr 1 <;> field_simp

section
variable {n : ℝ × ℝ → ℝ≥0∞} (hn : Measurable n)
  (H : ∀ a b, 0 ≤ a → 1 ≤ b → ∫⁻ p, ew a b p * n p ∂qu = ENNReal.ofReal (F a b)⁻¹)
include hn H

lemma scaled {t a b : ℝ} (ht : 0 < t) (ha : 0 ≤ a) (hb : 1 ≤ b) (htb : t ≤ b) :
    ∫⁻ p, ew a b p * n (t * p.1, t * p.2) ∂qu = ENNReal.ofReal (t ^ (-3 / 2 : ℝ)) * ENNReal.ofReal (F a b)⁻¹ := by
  have h1 := dens_scale ht (h := fun p => ew (a / t) (b / t) p * n p) ((ew_meas _ _).mul hn)
  rw [H _ _ (by positivity) ((one_le_div ht).2 htb)] at h1
  have e : ∀ p : ℝ × ℝ, ew (a / t) (b / t) (t * p.1, t * p.2) = ew a b p := by
    intro p; unfold ew; congr 3; field_simp
  simp only [e] at h1
  have ht2 : 0 < t ^ 2 := by positivity
  have h2 : ∫⁻ p, ew a b p * n (t * p.1, t * p.2) ∂qu =
      ENNReal.ofReal (t ^ 2)⁻¹ * ENNReal.ofReal (F (a / t) (b / t))⁻¹ := by
    rw [h1, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ ht2.ne', ENNReal.ofReal_one, one_mul]
  rw [h2, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), F_div ht ha (by linarith) (by linarith)]
  congr 1
  have h3 : t ^ (-3 / 2 : ℝ) = (t ^ 2)⁻¹ * √t := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_neg ht.le, ← Real.rpow_add ht]; norm_num
  have h4 := Real.sqrt_pos.2 ht
  have h5 := F_pos (a / t) (b / t)
  rw [h3]; field_simp

theorem n_scale {t : ℝ} (ht : 0 < t) :
    (fun p : ℝ × ℝ => n (t * p.1, t * p.2)) =ᵐ[qu] fun p => ENNReal.ofReal (t ^ (-3 / 2 : ℝ)) * n p := by
  have hb (j : ℕ) : max 1 t ≤ max 1 t + j := by linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
  have h1 (i j : ℕ) := scaled hn H ht (a := 0 + i) (b := max 1 t + j) (by positivity) ((le_max_left _ _).trans (hb j))
    ((le_max_right _ _).trans (hb j))
  refine dens_uniq (hn.comp (by fun_prop)) (hn.const_mul _) 0 (max 1 t) ?_ fun i j => ?_
  · have := h1 0 0
    simp only [Nat.cast_zero, add_zero] at this
    rw [this]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  · rw [h1 i j]
    simp only [mul_left_comm (ew _ _ _)]
    rw [lintegral_const_mul _ (ewn_meas hn _ _), H _ _ (by positivity) ((le_max_left _ _).trans (hb j))]

theorem lap_pos {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) : ∫⁻ p, ew a b p * n p ∂qu = ENNReal.ofReal (F a b)⁻¹ := by
  have ht : 0 < b⁻¹ := inv_pos.2 hb
  have h1 := dens_scale ht (h := fun p => ew a b p * n p) ((ew_meas _ _).mul hn)
  have e : ∀ p : ℝ × ℝ, ew a b (b⁻¹ * p.1, b⁻¹ * p.2) = ew (a / b) 1 p := by
    intro p; unfold ew; congr 3; field_simp
  rw [h1, lintegral_congr_ae ((n_scale hn H ht).mono fun p hp => by
    dsimp only at hp ⊢; rw [hp, e, mul_left_comm] : (fun p : ℝ × ℝ => ew a b (b⁻¹ * p.1, b⁻¹ * p.2) *
      n (b⁻¹ * p.1, b⁻¹ * p.2)) =ᵐ[qu] fun p => ENNReal.ofReal (b⁻¹ ^ (-3 / 2 : ℝ)) * (ew (a / b) 1 p * n p)),
    lintegral_const_mul _ (ewn_meas hn _ _), H _ _ (by positivity) le_rfl, ← mul_assoc,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have h2 : b⁻¹ ^ 2 * b⁻¹ ^ (-3 / 2 : ℝ) = (√b)⁻¹ := by
    rw [← Real.sqrt_inv, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_add ht]; norm_num
  rw [h2, F_div hb ha hb.le (by linarith), div_self hb.ne', mul_inv]

/-- The transform on the closed quadrant without the corner. -/
theorem lap_all {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : 0 < a + b) :
    ∫⁻ p, ew a b p * n p ∂qu = ENNReal.ofReal (F a b)⁻¹ := by
  let s : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1)
  have hs (k : ℕ) : 0 < s k := by simp only [s]; positivity
  have ls : Tendsto s atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have sm : Antitone s := fun i j hij => by
    simp only [s]; have : (i : ℝ) ≤ j := by exact_mod_cast hij
    gcongr
  have h1 := lintegral_tendsto_of_tendsto_of_monotone (μ := qu) (f := fun k p => ew a (b + s k) p * n p)
    (F := fun p => ew a b p * n p) (fun k => ((ew_meas _ _).mul hn).aemeasurable) ?_ ?_
  · refine tendsto_nhds_unique h1 ?_
    simp only [lap_pos hn H ha (add_pos_of_nonneg_of_pos hb (hs _))]
    refine ENNReal.tendsto_ofReal (Tendsto.inv₀ ?_ (F_pos _ _).ne')
    exact F_tendsto (.of_forall fun _ => ha) (.of_forall fun k => add_nonneg hb (hs k).le) h ha hb
      tendsto_const_nhds (by simpa using tendsto_const_nhds.add ls)
  · filter_upwards [qu_pos] with p hp i j hij
    dsimp only
    gcongr
    unfold ew
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
    have := mul_le_mul_of_nonneg_right (sm hij) hp.2.le
    linarith
  · filter_upwards with p
    have h2 : Tendsto (fun k => ew a (b + s k) p) atTop (𝓝 (ew a b p)) := by
      unfold ew
      refine ENNReal.tendsto_ofReal ((Real.continuous_exp.tendsto _).comp ?_)
      have h3 : Tendsto (fun k => b + s k) atTop (𝓝 b) := by simpa using tendsto_const_nhds.add ls
      exact (tendsto_const_nhds.add (h3.mul_const _)).neg
    exact ENNReal.Tendsto.mul_const h2 (Or.inl (ew_ne _ _ _).1)

end

lemma gamma2 {c : ℝ} (hc : 0 < c) : ∫⁻ x in Ioi 0, ENNReal.ofReal (x * Real.exp (-(c * x))) = ENNReal.ofReal (c ^ (-2 : ℝ)) := by
  have h1 := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 2) (by norm_num) hc
  have h2 : ∫ x in Ioi 0, x * Real.exp (-(c * x)) = c ^ (-2 : ℝ) := by
    rw [Real.Gamma_two, mul_one, Real.rpow_two] at h1
    rw [Real.rpow_neg hc.le, Real.rpow_two, ← inv_pow, ← one_div, ← h1]
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
    norm_num
  rw [← h2, ofReal_integral_eq_lintegral_ofReal ?_ ((ae_restrict_mem measurableSet_Ioi).mono fun x hx =>
    mul_nonneg (le_of_lt hx) (Real.exp_pos _).le)]
  by_contra hi
  rw [integral_undef hi] at h2
  exact absurd h2 (by positivity : (0 : ℝ) < c ^ (-2 : ℝ)).ne

lemma swap_l {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν]
    {f : α × β → ℝ≥0∞} (hf : Measurable f) : ∫⁻ x, ∫⁻ y, f (x, y) ∂ν ∂μ = ∫⁻ y, ∫⁻ x, f (x, y) ∂μ ∂ν :=
  lintegral_lintegral_swap (f := fun x y => f (x, y)) hf.aemeasurable

/-- Tonelli for four variables. -/
lemma rev4 {T : ℝ × ℝ × ℝ × ℝ → ℝ≥0∞} (hT : Measurable T) :
    ∫⁻ a, ∫⁻ b, ∫⁻ m, ∫⁻ x, T (a, b, m, x) ∂nu ∂nu ∂nu ∂nu = ∫⁻ x, ∫⁻ q, ∫⁻ a, T (a, q.2, q.1, x) ∂nu ∂qu ∂nu := by
  have s1 (a b : ℝ) : ∫⁻ m, ∫⁻ x, T (a, b, m, x) ∂nu ∂nu = ∫⁻ x, ∫⁻ m, T (a, b, m, x) ∂nu ∂nu :=
    swap_l (f := fun p : ℝ × ℝ => T (a, b, p.1, p.2)) (hT.comp (by fun_prop))
  have s2 (a : ℝ) : ∫⁻ b, ∫⁻ x, ∫⁻ m, T (a, b, m, x) ∂nu ∂nu ∂nu = ∫⁻ x, ∫⁻ b, ∫⁻ m, T (a, b, m, x) ∂nu ∂nu ∂nu :=
    swap_l (f := fun p : ℝ × ℝ => ∫⁻ m, T (a, p.1, m, p.2) ∂nu)
      (Measurable.lintegral_prod_right' (f := fun q : (ℝ × ℝ) × ℝ => T (a, q.1.1, q.2, q.1.2)) (hT.comp (by fun_prop)))
  have s3 : ∫⁻ a, ∫⁻ x, ∫⁻ b, ∫⁻ m, T (a, b, m, x) ∂nu ∂nu ∂nu ∂nu = ∫⁻ x, ∫⁻ a, ∫⁻ b, ∫⁻ m, T (a, b, m, x) ∂nu ∂nu ∂nu ∂nu :=
    swap_l (f := fun p : ℝ × ℝ => ∫⁻ b, ∫⁻ m, T (p.1, b, m, p.2) ∂nu ∂nu)
      (Measurable.lintegral_prod_right' (f := fun q : (ℝ × ℝ) × ℝ => ∫⁻ m, T (q.1.1, q.2, m, q.1.2) ∂nu)
        (Measurable.lintegral_prod_right' (f := fun q : ((ℝ × ℝ) × ℝ) × ℝ => T (q.1.1.1, q.1.2, q.2, q.1.1.2))
          (hT.comp (by fun_prop))))
  have s4 (x a : ℝ) : ∫⁻ b, ∫⁻ m, T (a, b, m, x) ∂nu ∂nu = ∫⁻ q, T (a, q.2, q.1, x) ∂qu :=
    (lintegral_prod_symm (fun q : ℝ × ℝ => T (a, q.2, q.1, x)) (hT.comp (by fun_prop)).aemeasurable).symm
  have s5 (x : ℝ) : ∫⁻ a, ∫⁻ q, T (a, q.2, q.1, x) ∂qu ∂nu = ∫⁻ q, ∫⁻ a, T (a, q.2, q.1, x) ∂nu ∂qu :=
    swap_l (f := fun p : ℝ × (ℝ × ℝ) => T (p.1, p.2.2, p.2.1, x)) (hT.comp (by fun_prop))
  simp only [s1, s2]
  rw [s3]
  simp only [s4, s5]

end CriticalFK.P454
