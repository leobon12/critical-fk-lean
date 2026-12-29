import CriticalFK.F09Proofs
import CriticalFK.P420Pushforward

noncomputable section
open scoped BigOperators ENNReal Classical
namespace CriticalFK.P420

theorem equality_mass_bound {E L : Type*} [Fintype E] [Fintype L]
    (M : Matrix E L ℤ) (w : E → ℝ) (a B : L → ℝ) (shift : E → ℝ)
    (C β : ℝ) (hw : ∀ e, 1 ≤ w e) (ha : ∀ l, 1 ≤ a l)
    (hB : ∀ l, 1 ≤ B l) (hC : 0 ≤ C) (q : (L → ℤ) → ℝ≥0∞)
    (hq : ∀ x, F09.InSlabs M w a B shift x →
      q x ≤ ENNReal.ofReal (C^Fintype.card L * ∏ l, (a l)⁻¹*(B l)^(-1-β))) :
    (∑' x, if F09.InSlabs M w a B shift x then q x else 0) ≤
      ENNReal.ofReal ((3*C)^Fintype.card L *
        Real.exp (-F09.rankIntegral M w a) * ∏ l, (B l)^(-β)) := by
  let S := (Fintype.piFinset (fun l => Finset.Icc (-⌈a l*B l⌉) ⌈a l*B l⌉)).filter
    (F09.InSlabs M w a B shift)
  have hS (x : L → ℤ) : x ∈ S ↔ F09.InSlabs M w a B shift x := by
    simp only [S, Finset.mem_filter, Fintype.mem_piFinset]
    constructor
    · exact And.right
    · intro hx
      refine ⟨fun l => Finset.mem_Icc.mpr ?_, hx⟩
      have hh := abs_le.mp (hx.1 l)
      have hc := Int.le_ceil (a l*B l)
      constructor
      · have : -(⌈a l*B l⌉ : ℝ) ≤ (x l : ℝ) := by linarith
        exact_mod_cast this
      · exact_mod_cast hh.2.trans hc
  obtain ⟨D, hD⟩ := F09.threshold_rank_minor_profit M w a
    (fun e => lt_of_lt_of_le zero_lt_one (hw e))
    (fun l => lt_of_lt_of_le zero_lt_one (ha l))
  have hnon : 0 ≤ C^Fintype.card L * ∏ l, (a l)⁻¹*(B l)^(-1-β) := by
    apply mul_nonneg (pow_nonneg hC _)
    apply Finset.prod_nonneg
    intro l _
    exact mul_nonneg (inv_nonneg.mpr ((ha l).trans' zero_le_one))
      (Real.rpow_nonneg ((hB l).trans' zero_le_one) _)
  have hfin (x) (hx : x ∈ S) : q x ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hq x ((hS x).mp hx))
  have hb := F09.lattice_equality_gain M D w a B shift C β hw ha hB hC S
    (fun x => (q x).toReal) (fun x hx => (hS x).mp hx)
    (fun x hx => ENNReal.toReal_le_of_le_ofReal hnon (hq x ((hS x).mp hx)))
  calc
    _ = ∑ x ∈ S, q x := by
      rw [tsum_eq_sum (s := S)]
      · exact Finset.sum_congr rfl fun x hx => if_pos ((hS x).mp hx)
      · intro x hx
        exact if_neg (fun he => hx ((hS x).mpr he))
    _ = ENNReal.ofReal (∑ x ∈ S, (q x).toReal) := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => ENNReal.toReal_nonneg)]
      exact Finset.sum_congr rfl fun x hx => (ENNReal.ofReal_toReal (hfin x hx)).symm
    _ ≤ ENNReal.ofReal ((3*C)^Fintype.card L * Real.exp (-D.profit w a) *
        ∏ l, (B l)^(-β)) := ENNReal.ofReal_le_ofReal hb
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      apply mul_le_mul_of_nonneg_right
      · exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hD))
          (pow_nonneg (mul_nonneg (by norm_num) hC) _)
      · exact Finset.prod_nonneg fun l _ => Real.rpow_nonneg ((hB l).trans' zero_le_one) _

end CriticalFK.P420
