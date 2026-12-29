import CriticalFK.S41Defs

/-! P281, part E: two changes of variables. Heights against perimeters, `l = e^m`; the quadrant against total length and split,
`(a,b) = (l(1-u), lu)`, `da db = l dl du`. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace CriticalFK.P281
open S41

/-- `l = e^{m + c}`. -/
theorem height_int (c : ℝ) (g : ℝ → ℝ≥0∞) :
    ∫⁻ m, g m = ∫⁻ l in Ioi (0 : ℝ), ENNReal.ofReal l⁻¹ * g (Real.log l - c) := by
  have h1 : ∫⁻ m, g m = ∫⁻ m, g (m - c) := (lintegral_sub_right_eq_self g c).symm
  have h2 := lintegral_image_eq_lintegral_abs_deriv_mul (s := Ioi (0 : ℝ)) (f := Real.log) (f' := fun l => l⁻¹) measurableSet_Ioi
    (fun l hl => (Real.hasDerivAt_log (ne_of_gt hl)).hasDerivWithinAt) Real.log_injOn_pos fun m => g (m - c)
  have h3 : Real.log '' Ioi 0 = univ := eq_univ_of_forall fun m => ⟨Real.exp m, Real.exp_pos m, Real.log_exp m⟩
  rw [h3, setLIntegral_univ] at h2
  rw [h1, h2]
  refine setLIntegral_congr_fun measurableSet_Ioi fun l hl => ?_
  rw [abs_of_pos (inv_pos.2 hl)]

theorem scale_int {l : ℝ} (hl : 0 < l) (k : ℝ → ℝ≥0∞) :
    ENNReal.ofReal l * ∫⁻ u in Ioo (0 : ℝ) 1, k (l * u) = ∫⁻ b in Ioo 0 l, k b := by
  have h2 := lintegral_image_eq_lintegral_abs_deriv_mul (s := Ioo (0 : ℝ) 1) (f := fun u => l * u) (f' := fun _ => l) measurableSet_Ioo
    (fun u _ => by simpa using ((hasDerivAt_id u).const_mul l).hasDerivWithinAt) (fun a _ b _ h => mul_left_cancel₀ hl.ne' h) k
  have h3 : (fun u => l * u) '' Ioo 0 1 = Ioo 0 l := by
    rw [Set.image_mul_left_Ioo hl]; simp
  rw [h3] at h2
  rw [h2, abs_of_pos hl, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

theorem quad_int {g : ℝ × ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ p in quadrant, ENNReal.ofReal ((p.1 + p.2) ^ (-2 : ℝ)) * g p =
      ∫⁻ l in Ioi (0 : ℝ), ENNReal.ofReal l⁻¹ * ∫⁻ u in Ioo (0 : ℝ) 1, g (l * (1 - u), l * u) := by
  set E : ℝ × ℝ → ℝ≥0∞ := quadrant.indicator fun p => ENNReal.ofReal ((p.1 + p.2) ^ (-2 : ℝ)) * g p with hE
  have mq : MeasurableSet quadrant := measurableSet_Ioi.prod measurableSet_Ioi
  have mE : Measurable E := (Measurable.mul (by fun_prop) hg).indicator mq
  have mS : Measurable fun q : ℝ × ℝ => E (q.2 - q.1, q.1) := mE.comp ((measurable_snd.sub measurable_fst).prodMk measurable_fst)
  rw [← lintegral_indicator mq, ← hE, Measure.volume_eq_prod, lintegral_prod_symm _ mE.aemeasurable]
  have h1 : ∀ b : ℝ, ∫⁻ a, E (a, b) = ∫⁻ l, E (l - b, b) := fun b => (lintegral_sub_right_eq_self (fun a => E (a, b)) b).symm
  simp only [h1]
  rw [lintegral_lintegral_swap (f := fun b l => E (l - b, b)) mS.aemeasurable, ← lintegral_indicator measurableSet_Ioi]
  refine lintegral_congr fun l => ?_
  by_cases hl : 0 < l
  · rw [indicator_of_mem (show l ∈ Ioi (0 : ℝ) from hl)]
    have h2 : ∀ b, E (l - b, b) = (Ioo 0 l).indicator (fun b => ENNReal.ofReal (l ^ (-2 : ℝ)) * g (l - b, b)) b := fun b => by
      by_cases hb : b ∈ Ioo 0 l
      · rw [indicator_of_mem hb, hE, indicator_of_mem (show (l - b, b) ∈ quadrant from ⟨sub_pos.2 hb.2, hb.1⟩)]
        simp
      · rw [indicator_of_notMem hb, hE, indicator_of_notMem fun h : (l - b, b) ∈ quadrant => hb ⟨h.2, sub_pos.1 h.1⟩]
    simp only [h2]
    rw [lintegral_indicator measurableSet_Ioo, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← scale_int hl fun b => g (l - b, b),
      ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    congr 2
    · rw [Real.rpow_neg hl.le, Real.rpow_two]; field_simp
    · funext u; congr 2; ring
  · rw [indicator_of_notMem (show l ∉ Ioi (0 : ℝ) from hl)]
    refine (lintegral_congr fun b => ?_).trans lintegral_zero
    rw [hE, indicator_of_notMem fun h : (l - b, b) ∈ quadrant => hl (by have h1 : 0 < l - b := h.1; have h2 : 0 < b := h.2; linarith)]

end CriticalFK.P281
