import CriticalFK.S13StatementsFiniteReference

/-! Positive, finite count normalizers at every positive scale. -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators
namespace CriticalFK.P308

lemma count_gaussian_summable (scale : ℝ) (hs : 0 < scale) :
    Summable (fun n : ℕ => Real.exp (-((n : ℝ) / scale - 1) ^ 2 / 2)) := by
  have hg : Summable (fun n : ℕ => Real.exp (3 / 2 : ℝ) *
      Real.exp ((n : ℝ) * (-scale⁻¹))) :=
    (Real.summable_exp_nat_mul_iff.mpr (neg_neg_of_pos (inv_pos.mpr hs))).mul_left _
  refine hg.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) fun n => ?_
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hsq := sq_nonneg ((n : ℝ) / scale - 2)
  simp only [div_eq_mul_inv] at hsq ⊢
  nlinarith

theorem D7_14_counts_of : CriticalFK.S13.D7_14_counts := by
  intro scale hs
  constructor
  · have hpos : 0 < S13.positiveCountMass scale 1 := by
      simp [S13.positiveCountMass, Real.exp_pos]
    exact hpos.trans_le (ENNReal.le_tsum 1)
  · apply lt_of_le_of_lt (ENNReal.tsum_le_tsum fun n => ?_)
      (lt_top_iff_ne_top.mpr (count_gaussian_summable scale hs).tsum_ofReal_ne_top)
    simp only [S13.positiveCountMass]
    split_ifs <;> simp

end CriticalFK.P308
