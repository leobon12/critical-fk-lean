import CriticalFK.P76BilinearMass
import Mathlib.Topology.Order.IntermediateValue

noncomputable section
open scoped NNReal ENNReal BigOperators

namespace CriticalFK.P76

lemma ennreal_contraction_zero {t d : ℝ≥0∞} (ht : t < 1) (hd : d ≠ ⊤)
    (h : d ≤ t*d) : d = 0 := by
  have ht' : t ≠ ⊤ := ne_top_of_lt ht
  have htR : t.toReal < 1 := by
    simpa using (ENNReal.toReal_lt_toReal ht' (by norm_num)).mpr ht
  have hR := (ENNReal.toReal_le_toReal hd (ENNReal.mul_ne_top ht' hd)).mpr h
  rw [ENNReal.toReal_mul] at hR
  have hz : d.toReal = 0 := by nlinarith [ENNReal.toReal_nonneg (a := d)]
  exact (ENNReal.toReal_eq_zero_iff d).mp hz |>.resolve_right hd

/-- The symmetric bilinear mass identity gives the exact contraction constant. -/
theorem bilinear_contraction_zero {t : ℝ≥0∞} (ht : t < 1)
    {a d : ℕ → ℝ≥0∞} (ha : (∑' p, a p) ≤ 4)
    (hd : (∑' p, d p) ≠ ⊤) (hzero : d 0 = 0)
    (hstep : ∀ p, d (p+1) ≤ (t/2)*(diskBilinear a d p + diskBilinear d a p)) :
    ∀ p, d p = 0 := by
  have htotal : (∑' p, d p) ≤ t*(∑' p, d p) := by
    calc
      _ = ∑' p, d (p+1) := by
        rw [tsum_eq_zero_add' ENNReal.summable, hzero, zero_add]
      _ ≤ ∑' p, (t/2)*(diskBilinear a d p + diskBilinear d a p) :=
        ENNReal.tsum_le_tsum hstep
      _ = (t/4)*((∑' p, a p)*(∑' p, d p)) := by
        rw [ENNReal.tsum_mul_left, ENNReal.tsum_add, diskBilinear_sum_sym]
        have hh : (1/2 : ℝ≥0∞)*(1/2)=1/4 := by
          simpa using congrArg (fun x : ℝ≥0 => (x : ℝ≥0∞))
            (show (1/2 : ℝ≥0)*(1/2)=1/4 by norm_num)
        calc
          _ = t*((1/2)*(1/2))*((∑' p, a p)*(∑' p, d p)) := by
            simp only [div_eq_mul_inv]; ring
          _ = _ := by rw [hh]; simp only [div_eq_mul_inv]; ring
      _ ≤ (t/4)*(4*(∑' p, d p)) := by gcongr
      _ = t*(∑' p, d p) := by
        have h4 : (1/4 : ℝ≥0∞)*4 = 1 := by
          rw [one_div, ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]
        calc
          _ = t*((1/4)*4)*(∑' p, d p) := by simp only [div_eq_mul_inv]; ring
          _ = _ := by rw [h4, mul_one]
  have he := ennreal_contraction_zero ht hd htotal
  intro p
  exact le_antisymm (by simpa [he] using ENNReal.le_tsum (f := d) p) zero_le

/-- An absolutely summable solution cannot cross norm two below criticality. -/
lemma norm_ne_two {t n : ℝ} (ht : t < 1) (h : n ≤ 1+(t/4)*(n*n)) : n ≠ 2 := by
  intro he
  rw [he] at h
  nlinarith

theorem norm_branch_lt_two {a b : ℝ} {n t : ℝ → ℝ} (hab : a ≤ b)
    (hc : ContinuousOn n (Set.Icc a b)) (ha : n a < 2)
    (ht : ∀ x ∈ Set.Icc a b, t x < 1)
    (hineq : ∀ x ∈ Set.Icc a b, n x ≤ 1+(t x/4)*(n x*n x)) : n b < 2 := by
  by_contra h
  have hb : 2 ≤ n b := le_of_not_gt h
  obtain ⟨x, hx, he⟩ := intermediate_value_Icc hab hc ⟨ha.le, hb⟩
  exact norm_ne_two (ht x hx) (hineq x hx) he

end CriticalFK.P76
