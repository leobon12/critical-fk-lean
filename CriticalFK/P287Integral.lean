import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Measure.Prod

/-! P287, 2: integrals of powers and exponentials on the half-line, in `ℝ≥0∞`. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace CriticalFK.P287

/-- `∫_x^∞ z^{-1-b} dz = x^{-b}/b`. -/
theorem lint_tail {b x : ℝ} (hb : 0 < b) (hx : 0 < x) :
    ∫⁻ z in Ioi x, ENNReal.ofReal (z ^ (-1 - b)) = ENNReal.ofReal (x ^ (-b) / b) := by
  rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_Ioi_rpow_of_lt (by linarith) hx)
    ((ae_restrict_mem measurableSet_Ioi).mono fun z hz => (Real.rpow_pos_of_pos (hx.trans hz) _).le),
    integral_Ioi_rpow_of_lt (by linarith) hx]
  congr 1
  rw [show (-1 - b + 1 : ℝ) = -b by ring, neg_div, div_neg, neg_neg]

/-- `∫_0^x z^{q-1} dz = x^q/q`. -/
theorem lint_head {q x : ℝ} (hq : 0 < q) (hx : 0 ≤ x) :
    ∫⁻ z in Ioc 0 x, ENNReal.ofReal (z ^ (q - 1)) = ENNReal.ofReal (x ^ q / q) := by
  have hi := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := x) (r := q - 1) (by linarith)).1
  rw [← ofReal_integral_eq_lintegral_ofReal hi
    ((ae_restrict_mem measurableSet_Ioc).mono fun z hz => (Real.rpow_pos_of_pos hz.1 _).le),
    ← intervalIntegral.integral_of_le hx, integral_rpow (Or.inl (by linarith)), sub_add_cancel, Real.zero_rpow hq.ne', sub_zero]

theorem lint_exp {l x : ℝ} (hl : 0 < l) (hx : 0 ≤ x) :
    ∫⁻ t in Ioc 0 x, ENNReal.ofReal (l * Real.exp (-(l * t))) = ENNReal.ofReal (1 - Real.exp (-(l * x))) := by
  have hc : Continuous fun t : ℝ => l * Real.exp (-(l * t)) := by fun_prop
  rw [← ofReal_integral_eq_lintegral_ofReal (hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    (.of_forall fun t => by positivity), ← intervalIntegral.integral_of_le hx,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => -Real.exp (-(l * t))) (fun t _ => ?_) (hc.intervalIntegrable _ _)]
  · congr 1; simp; ring
  · have h := (((hasDerivAt_id t).const_mul l).neg.exp).neg
    refine h.congr_deriv ?_
    simp [mul_comm]

/-- `∫_0^∞ (1-e^{-lz}) z^{-1-b} dz = l^b Γ(1-b)/b`. -/
theorem lint_levy {b l : ℝ} (hb : 0 < b) (hb1 : b < 1) (hl : 0 < l) :
    ∫⁻ z in Ioi 0, ENNReal.ofReal (1 - Real.exp (-(l * z))) * ENNReal.ofReal (z ^ (-1 - b)) =
      ENNReal.ofReal (l ^ b * (Real.Gamma (1 - b) / b)) := by
  let g : ℝ → ℝ → ℝ≥0∞ := fun z t => (Ioi (0 : ℝ)).indicator (fun t => (Iic z).indicator
    (fun t => ENNReal.ofReal (l * Real.exp (-(l * t))) * ENNReal.ofReal (z ^ (-1 - b))) t) t
  have hg : Measurable (Function.uncurry g) := by
    have e : Function.uncurry g = {p : ℝ × ℝ | 0 < p.2 ∧ p.2 ≤ p.1}.indicator
        fun p => ENNReal.ofReal (l * Real.exp (-(l * p.2))) * ENNReal.ofReal (p.1 ^ (-1 - b)) := by
      funext ⟨z, t⟩
      by_cases h1 : 0 < t <;> by_cases h2 : t ≤ z <;> simp [g, indicator, h1, h2]
    rw [e]
    refine Measurable.indicator (by fun_prop) ?_
    exact (measurableSet_lt measurable_const measurable_snd).inter (measurableSet_le measurable_snd measurable_fst)
  have h1 : ∀ z ∈ Ioi (0 : ℝ), ENNReal.ofReal (1 - Real.exp (-(l * z))) * ENNReal.ofReal (z ^ (-1 - b)) = ∫⁻ t, g z t := by
    intro z hz
    rw [← lint_exp hl (le_of_lt hz), ← lintegral_mul_const _ (by fun_prop), ← lintegral_indicator measurableSet_Ioc]
    refine lintegral_congr fun t => ?_
    by_cases h1 : 0 < t <;> by_cases h2 : t ≤ z <;> simp [g, indicator, h1, h2]
  rw [setLIntegral_congr_fun measurableSet_Ioi h1, lintegral_lintegral_swap hg.aemeasurable]
  have h2 : ∀ t : ℝ, ∫⁻ z in Ioi 0, g z t = (Ioi (0 : ℝ)).indicator
      (fun t => ENNReal.ofReal (l / b * (t ^ ((1 - b) - 1) * Real.exp (-(l * t))))) t := by
    intro t
    by_cases ht : 0 < t
    · rw [indicator_of_mem (mem_Ioi.2 ht)]
      have e : ∀ z, g z t = ENNReal.ofReal (l * Real.exp (-(l * t))) * (Ici t).indicator (fun z => ENNReal.ofReal (z ^ (-1 - b))) z := by
        intro z
        by_cases h2 : t ≤ z <;> simp [g, indicator, ht, h2]
      simp_rw [e]
      rw [lintegral_const_mul _ (Measurable.indicator (by fun_prop) measurableSet_Ici), lintegral_indicator measurableSet_Ici,
        Measure.restrict_restrict measurableSet_Ici, inter_eq_left.2 (show Ici t ⊆ Ioi 0 from fun z hz => mem_Ioi.2 (ht.trans_le hz)),
        setLIntegral_congr Ioi_ae_eq_Ici.symm, lint_tail hb ht, ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [show (1 - b - 1 : ℝ) = -b by ring]; ring
    · rw [indicator_of_notMem (by simpa using ht)]
      simp [g, ht]
  simp_rw [h2]
  rw [lintegral_indicator measurableSet_Ioi, ← ofReal_integral_eq_lintegral_ofReal]
  · rw [integral_const_mul, Real.integral_rpow_mul_exp_neg_mul_Ioi (by linarith) hl]
    congr 1
    rw [Real.div_rpow zero_le_one hl.le, Real.one_rpow, Real.rpow_sub hl, Real.rpow_one]
    have := (Real.rpow_pos_of_pos hl b).ne'
    field_simp
  · refine Integrable.const_mul ?_ _
    have h := Real.GammaIntegral_convergent (s := 1 - b) (by linarith)
    have h3 := (integrableOn_Ioi_comp_mul_left_iff (fun x => Real.exp (-x) * x ^ (1 - b - 1)) 0 hl).2 (by simpa using h)
    refine (h3.const_mul (l ^ (1 - b - 1))⁻¹).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Real.mul_rpow hl.le (le_of_lt ht)]
    have := (Real.rpow_pos_of_pos hl (1 - b - 1)).ne'
    field_simp
  · exact (ae_restrict_mem measurableSet_Ioi).mono fun t ht => by
      have := Real.rpow_pos_of_pos ht (1 - b - 1)
      show (0 : ℝ) ≤ _
      positivity

end CriticalFK.P287
