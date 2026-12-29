import CriticalFK.P432Hom

/-! P432, part 21: the factor of the first side: it is `π κ² D_1{L > t, R < M t}`, hence a multiple of `t^{1/2}`. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT
open CriticalFK.S41 (len bank chainLen chainBy D1 D3)
open scoped ENNReal NNReal Classical

namespace CriticalFK.P432

variable {G : Set HField}

/-- `s ^ (-1/2)` on the half-line. -/
theorem half_ind (g : ℝ → ℝ≥0∞) : ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (s ^ (-(1 / 2) : ℝ)) * g s = ∫⁻ s, ww s * g s := by
  rw [← lintegral_indicator measurableSet_Ioi]
  refine lintegral_congr fun s => ?_
  unfold ww
  by_cases h : 0 < s
  · rw [indicator_of_mem (show s ∈ Ioi (0 : ℝ) from h), ite_eq_left h]
  · rw [indicator_of_notMem (show s ∉ Ioi (0 : ℝ) from h), ite_eq_right h, zero_mul]

/-- The Beta integral `∫_0^1 u^{-1/2} (1-u)^{-1/2} du`. -/
def be : ℝ≥0∞ := ∫⁻ u, ww u * ww (1 - u)

theorem be_eq : be = ENNReal.ofReal (ProbabilityTheory.beta (1 / 2) (1 / 2)) := by
  have hb := ProbabilityTheory.beta_pos (α := 1 / 2) (β := 1 / 2) (by norm_num) (by norm_num)
  have h := ProbabilityTheory.lintegral_betaPDF_eq_one (α := 1 / 2) (β := 1 / 2) (by norm_num) (by norm_num)
  have e : ∀ u : ℝ, ww u * ww (1 - u) = ENNReal.ofReal (ProbabilityTheory.beta (1 / 2) (1 / 2)) * ProbabilityTheory.betaPDF (1 / 2) (1 / 2) u := fun u => by
    rw [ProbabilityTheory.betaPDF_eq, ← ENNReal.ofReal_mul hb.le]
    unfold ww
    by_cases h1 : 0 < u
    · by_cases h2 : u < 1
      · rw [ite_eq_left h1, ite_eq_left (sub_pos.2 h2), ite_eq_left ⟨h1, h2⟩, ← ENNReal.ofReal_mul (Real.rpow_nonneg h1.le _)]
        congr 1
        rw [show (1 / 2 - 1 : ℝ) = -(1 / 2) by norm_num]
        field_simp
      · rw [ite_eq_right (c := 0 < 1 - u) fun h' => h2 (sub_pos.1 h'), ite_eq_right (c := 0 < u ∧ u < 1) fun h' => h2 h'.2]; simp
    · rw [ite_eq_right (c := 0 < u) h1, ite_eq_right (c := 0 < u ∧ u < 1) fun h' => h1 h'.1]; simp
  unfold be
  simp only [e]
  have mb : Measurable (ProbabilityTheory.betaPDF (1 / 2) (1 / 2)) := (ProbabilityTheory.measurable_betaPDFReal _ _).ennreal_ofReal
  rw [lintegral_const_mul _ mb, h, mul_one]

theorem be_pos : 0 < be := by
  rw [be_eq]; exact ENNReal.ofReal_pos.2 (ProbabilityTheory.beta_pos (by norm_num) (by norm_num))
theorem be_fin : be < ⊤ := by rw [be_eq]; exact ENNReal.ofReal_lt_top

theorem scale_int {S : ℝ} (hS : 0 < S) {f : ℝ → ℝ≥0∞} (hf : Measurable f) : ∫⁻ x, f x = ENNReal.ofReal S * ∫⁻ x, f (S * x) := by
  have h := congrArg (fun m : Measure ℝ => ∫⁻ x, f x ∂m) (Real.smul_map_volume_mul_left hS.ne')
  simp only [lintegral_smul_measure, lintegral_map hf (measurable_const_mul S)] at h
  rw [abs_of_pos hS] at h
  exact h.symm

theorem conv_ww {S : ℝ} (hS : 0 < S) : ∫⁻ x, ww x * ww (S - x) = be := by
  have m : Measurable fun x => ww x * ww (S - x) := measurable_ww.mul (measurable_ww.comp (measurable_const.sub measurable_id))
  rw [scale_int hS m]
  have e : ∀ x, ww (S * x) * ww (S - S * x) = ENNReal.ofReal S⁻¹ * (ww x * ww (1 - x)) := fun x => by
    rw [show S - S * x = S * (1 - x) by ring, ww_mul hS, ww_mul hS, mul_mul_mul_comm, ofReal_rpow_mul hS,
      show (-(1 / 2) + -(1 / 2) : ℝ) = -1 by norm_num, Real.rpow_neg_one]
  simp only [e]
  have m' : Measurable fun x => ww x * ww (1 - x) := measurable_ww.mul (measurable_ww.comp (measurable_const.sub measurable_id))
  rw [lintegral_const_mul _ m', ← mul_assoc, ← ENNReal.ofReal_mul hS.le,
    mul_inv_cancel₀ hS.ne', ENNReal.ofReal_one, one_mul]
  rfl

/-- Convolution of the two lengths. -/
theorem conv_two {f : ℝ → ℝ≥0∞} (hf : Measurable f) : ∫⁻ x, ww x * ∫⁻ y, ww y * f (x + y) = be * ∫⁻ S in Ioi 0, f S := by
  have m0 : Measurable fun q : ℝ × ℝ => ww q.1 * (ww (q.2 - q.1) * f q.2) :=
    (measurable_ww.comp measurable_fst).mul ((measurable_ww.comp (measurable_snd.sub measurable_fst)).mul (hf.comp measurable_snd))
  have e1 : ∀ x : ℝ, ww x * ∫⁻ y, ww y * f (x + y) = ∫⁻ S, ww x * (ww (S - x) * f S) := fun x => by
    have m1 : Measurable fun S => ww (S - x) * f S := (measurable_ww.comp (measurable_id.sub_const x)).mul hf
    rw [lintegral_const_mul _ m1, ← lintegral_add_left_eq_self (μ := volume) (fun S => ww (S - x) * f S) x]
    simp only [add_sub_cancel_left]
  simp only [e1]
  rw [lintegral_lintegral_swap m0.aemeasurable, ← lintegral_const_mul _ hf, ← lintegral_indicator measurableSet_Ioi]
  refine lintegral_congr fun S => ?_
  have m2 : Measurable fun x => ww x * ww (S - x) := measurable_ww.mul (measurable_ww.comp (measurable_const.sub measurable_id))
  have e2 : ∫⁻ x, ww x * (ww (S - x) * f S) = (∫⁻ x, ww x * ww (S - x)) * f S := by
    rw [← lintegral_mul_const _ m2]; simp only [mul_assoc]
  rw [e2]
  by_cases h : 0 < S
  · rw [indicator_of_mem (show S ∈ Ioi (0 : ℝ) from h), conv_ww h]
  · rw [indicator_of_notMem (show S ∉ Ioi (0 : ℝ) from h)]
    have : ∀ x, ww x * ww (S - x) = 0 := fun x => by
      unfold ww
      by_cases h1 : 0 < x
      · rw [ite_eq_right (c := 0 < S - x) (fun h2 => h (by linarith)), mul_zero]
      · rw [ite_eq_right h1, zero_mul]
    simp [this]

theorem Ax_eq (hG : Ok3 G) (M : ℝ) {t : ℝ} (ht : 0 < t) : Ax hG M t =
    ka .right ^ 2 * be * ∫⁻ r, (if t < tl hG .left (plainBeads 2 r) ∧ tl hG .right (plainBeads 2 r) < M * t then 1 else 0) ∂D1 := by
  have mm := measurable_mx hG M
  have m1 : ∀ a : ℝ, Measurable fun b : ℝ => mx hG M (a + t + b, t) := fun a => mm.comp ((measurable_const.add measurable_id).prodMk measurable_const)
  have m0 : Measurable fun S : ℝ => mx hG M (S + t, t) := mm.comp ((measurable_id.add_const t).prodMk measurable_const)
  have e1 : ∀ a : ℝ, ∫⁻ r', mx hG M (a + t + tl hG .right (plainBeads 2 r'), t) ∂D1 = ka .right * ∫⁻ y, ww y * mx hG M (a + y + t, t) := fun a => by
    rw [len_law hG .right (m1 a), half_ind]
    simp only [add_right_comm]
  have m2 : Measurable fun q : ℝ × ℝ => ww q.2 * mx hG M (q.1 + q.2 + t, t) :=
    (measurable_ww.comp measurable_snd).mul (mm.comp (((measurable_fst.add measurable_snd).add_const t).prodMk measurable_const))
  have m3 : Measurable fun a : ℝ => ka .right * ∫⁻ y, ww y * mx hG M (a + y + t, t) := (m2.lintegral_prod_right').const_mul _
  unfold Ax
  simp only [e1]
  rw [len_law hG .right m3, half_ind]
  have e2 : ∀ x, ww x * (ka .right * ∫⁻ y, ww y * mx hG M (x + y + t, t)) = ka .right * (ww x * ∫⁻ y, ww y * mx hG M (x + y + t, t)) := fun x =>
    mul_left_comm _ _ _
  simp only [e2]
  have m4 : Measurable fun x => ww x * ∫⁻ y, ww y * mx hG M (x + y + t, t) := measurable_ww.mul m2.lintegral_prod_right'
  rw [lintegral_const_mul _ m4, conv_two m0]
  have e3 : ∫⁻ S in Ioi 0, mx hG M (S + t, t) = ∫⁻ r, (if t < tl hG .left (plainBeads 2 r) ∧ tl hG .right (plainBeads 2 r) < M * t then 1 else 0) ∂D1 := by
    have h1 := move_half ht.le (fun _ => 1) (fun S => mx hG M (S, t))
    simp only [one_mul] at h1
    rw [h1]
    have mH : Measurable fun q : ℝ × Cn => if t < q.1 ∧ tl hG .right q.2 < M * t then (1 : ℝ≥0∞) else 0 :=
      mite (mand (measurableSet_lt measurable_const measurable_fst) (measurableSet_lt ((measurable_tl hG .right).comp measurable_snd) measurable_const)) measurable_const
    refine Eq.trans (setLIntegral_congr_fun measurableSet_Ioi fun T _ => ?_) (disint_len hG .left mH)
    unfold mx P291.mass
    by_cases h : t < T
    · simp only [h, true_and, if_true, one_mul]
    · simp only [h, false_and, if_false, zero_mul, lintegral_zero]
  rw [e3]
  ring

theorem Ax_scale (hG : Ok3 G) (M : ℝ) {t : ℝ} (ht : 0 < t) : Ax hG M t = ENNReal.ofReal (t ^ (1 / 2 : ℝ)) * Ax hG M 1 := by
  rw [Ax_eq hG M ht, Ax_eq hG M one_pos]
  have mg : Measurable fun p : ℝ × ℝ => if t < p.1 ∧ p.2 < M * t then (1 : ℝ≥0∞) else 0 :=
    mite (mand (measurableSet_lt measurable_const measurable_fst) (measurableSet_lt measurable_snd measurable_const)) measurable_const
  have h := hom_one hG ht mg
  have e : ∀ a b : ℝ, (if t < t * a ∧ t * b < M * t then (1 : ℝ≥0∞) else 0) = if 1 < a ∧ b < M * 1 then 1 else 0 := fun a b => by
    have : t < t * a ∧ t * b < M * t ↔ 1 < a ∧ b < M * 1 := by
      rw [lt_mul_iff_one_lt_right ht, mul_comm M t, mul_lt_mul_iff_right₀ ht, mul_one]
    simp only [this]
  simp only [e] at h
  rw [h]
  rw [show ∀ a b c d x : ℝ≥0∞, x * (a * b * (c * d)) = a * b * ((x * c) * d) from fun a b c d x => by ring, ofReal_rpow_mul ht]
  norm_num

end CriticalFK.P432
