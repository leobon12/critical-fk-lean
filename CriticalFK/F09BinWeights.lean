import CriticalFK.F09Lattice
import Mathlib.Analysis.SpecialFunctions.Log.Basic

noncomputable section
open scoped BigOperators
namespace CriticalFK.F09

variable {E L : Type*} [Fintype E] [Fintype L]

theorem Minor.exp_neg_profit {M : Matrix E L ℤ} (D : Minor M)
    (w : E → ℝ) (a : L → ℝ) (hw : ∀ e, 0 < w e) (ha : ∀ l, 0 < a l) :
    Real.exp (-D.profit w a) = (∏ i, w (D.row i)) * (∏ i, a (D.col i))⁻¹ := by
  rw [Minor.profit, neg_sub, Real.exp_sub, Real.exp_sum, Real.exp_sum]
  simp_rw [Real.exp_log (hw _), Real.exp_log (ha _)]
  rfl

theorem bin_factor (a B β : ℝ) (hB : 0 < B) :
    a⁻¹ * B ^ (-1 - β) = (a * B)⁻¹ * B ^ (-β) := by
  rw [sub_eq_add_neg, Real.rpow_add hB, Real.rpow_neg_one, mul_inv]
  ring

/-- The unused bin powers pay for all the unselected displacement coordinates.
Selected columns have an additional inverse bin factor, which can be discarded. -/
theorem bin_product_le {M : Matrix E L ℤ} (D : Minor M)
    (a B : L → ℝ) (β : ℝ) (ha : ∀ l, 0 < a l) (hB : ∀ l, 1 ≤ B l) :
    (∏ l : D.Free, a l.val * B l.val) * (∏ l, (a l)⁻¹ * (B l) ^ (-1 - β)) ≤
      (∏ i, a (D.col i))⁻¹ * ∏ l, (B l) ^ (-β) := by
  classical
  have hBp (l) : 0 < B l := lt_of_lt_of_le zero_lt_one (hB l)
  have hfree : (∏ l : D.Free, a l.val * B l.val) ≠ 0 :=
    ne_of_gt (Finset.prod_pos (fun l _ => mul_pos (ha _) (hBp _)))
  have heq : (∏ l : D.Free, a l.val * B l.val) *
      (∏ l, (a l)⁻¹ * (B l) ^ (-1 - β)) =
      (∏ i, a (D.col i))⁻¹ * (∏ i, B (D.col i))⁻¹ * ∏ l, (B l) ^ (-β) := by
    simp_rw [bin_factor _ _ _ (hBp _)]
    have hqeq : (∏ l, (a l * B l)⁻¹ * (B l) ^ (-β)) =
        (∏ l, a l * B l)⁻¹ * ∏ l, (B l) ^ (-β) := by
      rw [Finset.prod_mul_distrib, Finset.prod_inv_distrib]
    rw [hqeq, D.prod_columns (fun l => a l * B l)]
    have hs : (∏ i, a (D.col i) * B (D.col i)) =
        (∏ i, a (D.col i)) * ∏ i, B (D.col i) := Finset.prod_mul_distrib
    rw [hs, mul_inv, mul_inv]
    calc _ = ((∏ i, a (D.col i))⁻¹ * (∏ i, B (D.col i))⁻¹ *
        ∏ l, (B l) ^ (-β)) *
        ((∏ l : D.Free, a l.val * B l.val) * (∏ l : D.Free, a l.val * B l.val)⁻¹) := by ring
      _ = _ := by rw [mul_inv_cancel₀ hfree, mul_one]
  rw [heq]
  have hprod : 1 ≤ ∏ i, B (D.col i) := Finset.one_le_prod₀ (fun i _ => hB _)
  have hinv : (∏ i, B (D.col i))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hprod
  calc (∏ i, a (D.col i))⁻¹ * (∏ i, B (D.col i))⁻¹ * ∏ l, (B l) ^ (-β)
      ≤ (∏ i, a (D.col i))⁻¹ * 1 * ∏ l, (B l) ^ (-β) := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hinv (inv_nonneg.mpr
            (Finset.prod_nonneg (fun i _ => (ha _).le))))
          (Finset.prod_nonneg (fun l _ => Real.rpow_nonneg (hBp l).le _))
    _ = _ := by ring

theorem lattice_equality_gain (M : Matrix E L ℤ) (D : Minor M)
    (w : E → ℝ) (a B : L → ℝ) (shift : E → ℝ) (C β : ℝ)
    (hw : ∀ e, 1 ≤ w e) (ha : ∀ l, 1 ≤ a l) (hB : ∀ l, 1 ≤ B l)
    (hC : 0 ≤ C) (S : Finset (L → ℤ)) (p : (L → ℤ) → ℝ)
    (hS : ∀ x ∈ S, InSlabs M w a B shift x)
    (hp : ∀ x ∈ S, p x ≤ C ^ Fintype.card L *
      ∏ l, (a l)⁻¹ * (B l) ^ (-1 - β)) :
    ∑ x ∈ S, p x ≤ (3 * C) ^ Fintype.card L * Real.exp (-D.profit w a) *
      ∏ l, (B l) ^ (-β) := by
  classical
  have hap (l) : 0 < a l := lt_of_lt_of_le zero_lt_one (ha l)
  have hwp (e) : 0 < w e := lt_of_lt_of_le zero_lt_one (hw e)
  have hBp (l) : 0 < B l := lt_of_lt_of_le zero_lt_one (hB l)
  let q := ∏ l, (a l)⁻¹ * (B l) ^ (-1 - β)
  have hq : 0 ≤ q := Finset.prod_nonneg (fun l _ =>
    mul_nonneg (inv_nonneg.mpr (hap l).le) (Real.rpow_nonneg (hBp l).le _))
  have hc := slab_card_le D w a B shift hw ha hB S hS
  have hb := bin_product_le D a B β hap hB
  have hscale : 0 ≤ (3 * C) ^ Fintype.card L * ∏ i, w (D.row i) :=
    mul_nonneg (pow_nonneg (mul_nonneg (by norm_num) hC) _)
      (Finset.prod_nonneg (fun i _ => (hwp _).le))
  calc ∑ x ∈ S, p x ≤ S.card * (C ^ Fintype.card L * q) := by
        simpa only [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum hp
    _ ≤ (3 ^ Fintype.card L * (∏ i, w (D.row i)) *
        ∏ l : D.Free, a l.val * B l.val) * (C ^ Fintype.card L * q) :=
      mul_le_mul_of_nonneg_right hc (mul_nonneg (pow_nonneg hC _) hq)
    _ = ((3 * C) ^ Fintype.card L * ∏ i, w (D.row i)) *
        ((∏ l : D.Free, a l.val * B l.val) * q) := by rw [mul_pow]; ring
    _ ≤ ((3 * C) ^ Fintype.card L * ∏ i, w (D.row i)) *
        ((∏ i, a (D.col i))⁻¹ * ∏ l, (B l) ^ (-β)) :=
      mul_le_mul_of_nonneg_left hb hscale
    _ = _ := by rw [D.exp_neg_profit w a hwp hap]; ring

#print axioms lattice_equality_gain
end CriticalFK.F09
