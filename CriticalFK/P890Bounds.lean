import CriticalFK.P719Plan
import CriticalFK.P601Basic

/-! The area-density bound used to start the contraction iteration. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint MoT
open scoped ENNReal Classical

namespace CriticalFK.P890
open S49 ST3 P719

theorem area_window_bound (marks : E1_marks) {l a b : ℝ}
    (hl : 0 < l) (ha : 0 < a) (hab : a < b) :
    coreLaw l {y | ENNReal.ofReal a ≤ mass 2 y.1 ∧ mass 2 y.1 ≤ ENNReal.ofReal b} ≤
      ENNReal.ofReal (b / a) * ENNReal.ofReal (l ^ 2) := by
  have hb : 0 < b := ha.trans hab
  obtain ⟨hs, h1, h2, h3, -⟩ := marks l hl
  have mm : Measurable fun h : PField => (mass 2 h).toReal :=
    P601.measurable_mass.ennreal_toReal
  have e : coreLaw l {y | ENNReal.ofReal a ≤ mass 2 y.1 ∧ mass 2 y.1 ≤ ENNReal.ofReal b} =
      discLaw 2 l {h | ENNReal.ofReal a ≤ mass 2 h ∧ mass 2 h ≤ ENNReal.ofReal b} := by
    have he : {y : Core | ENNReal.ofReal a ≤ mass 2 y.1 ∧ mass 2 y.1 ≤ ENNReal.ofReal b} =
        {h : PField | ENNReal.ofReal a ≤ mass 2 h ∧ mass 2 h ≤ ENNReal.ofReal b} ×ˢ
          (univ : Set LoopCollection) := by ext y; simp
    rw [he, coreLaw, Measure.prod_prod, measure_univ, mul_one]
  rw [e]
  calc _ ≤ discLaw 2 l ((fun h : PField => (mass 2 h).toReal) ⁻¹' Icc a b) := by
        refine measure_mono fun h hh => ⟨?_, ?_⟩
        · exact (ENNReal.ofReal_le_iff_le_toReal (hh.2.trans_lt ENNReal.ofReal_lt_top).ne).1 hh.1
        · exact ENNReal.toReal_le_of_le_ofReal (ha.trans hab).le hh.2
    _ = ∫⁻ v in Icc a b, ENNReal.ofReal v * S04.areaDensity 1 l v := by
        rw [← Measure.map_apply mm measurableSet_Icc, h3, withDensity_apply _ measurableSet_Icc]
    _ ≤ ∫⁻ _ in Icc a b, ENNReal.ofReal (l ^ 2 / a) := by
        refine setLIntegral_mono' measurableSet_Icc fun v hv => ?_
        have hv0 : 0 < v := ha.trans_le hv.1
        rw [S04.areaDensity, ite_eq_left hv0, ← ENNReal.ofReal_mul hv0.le]
        apply ENNReal.ofReal_le_ofReal
        have e2 : v ^ (-1 - (1 : ℝ)) = (v ^ 2)⁻¹ := by
          rw [show (-1 - 1 : ℝ) = -((2 : ℕ) : ℝ) by norm_num,
            Real.rpow_neg hv0.le, Real.rpow_natCast]
        have e3 : l ^ (2 * (1 : ℝ)) = l ^ 2 := by rw [mul_one]; exact Real.rpow_two l
        rw [e2, e3, Real.Gamma_one]
        have he : Real.exp (-(l ^ 2) / v) ≤ 1 := Real.exp_le_one_iff.2
          (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (sq_nonneg l)) hv0.le)
        have heq : v * (l ^ 2 / 1 * (v ^ 2)⁻¹ * Real.exp (-(l ^ 2) / v)) =
            (l ^ 2 / v) * Real.exp (-(l ^ 2) / v) := by field_simp
        rw [heq]
        exact (mul_le_of_le_one_right (by positivity) he).trans
          (div_le_div_of_nonneg_left (sq_nonneg l) ha hv.1)
    _ = ENNReal.ofReal (l ^ 2 / a) * ENNReal.ofReal (b - a) := by
        rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Icc]
    _ ≤ ENNReal.ofReal (l ^ 2 / a) * ENNReal.ofReal b :=
        mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (show b - a ≤ b by linarith))
    _ = _ := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        ring

end CriticalFK.P890

#print axioms CriticalFK.P890.area_window_bound
