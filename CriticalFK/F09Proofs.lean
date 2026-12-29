import CriticalFK.F09MinorProfit
import CriticalFK.F09BasisIntegral
import CriticalFK.F09BinWeights

/-! Final assembly of Lemma 11.9 and Proposition 11.10.
The types agree with `F09Statement`; that specification is not imported. -/

noncomputable section
open scoped BigOperators
open MeasureTheory
namespace CriticalFK.F09

variable {E L : Type*} [Fintype E] [Fintype L]

/-- Lemma 11.9: select a nonzero minor in the original integer matrix. -/
theorem threshold_rank_minor_profit (M : Matrix E L ℤ) (w : E → ℝ) (a : L → ℝ)
    (hw : ∀ e, 0 < w e) (ha : ∀ l, 0 < a l) :
    ∃ D : Minor M, rankIntegral M w a ≤ D.profit w a := by
  classical
  obtain ⟨b, hb, hmax⟩ := exists_max_weight_basis (augmentedMatrix M)
    (Sum.elim (fun e => Real.log (w e)) (fun l => Real.log (a l)))
    ⟨Sum.inl, by rw [augmentedMatrix_identity, Matrix.det_one]; norm_num⟩
  obtain ⟨D, hD⟩ := basis_minor_profit M b hb w a
  refine ⟨D, ?_⟩
  rw [hD]
  exact rankIntegral_le_basis_weight M w a b hb hmax

/-- Proposition 11.10, in the quantitative form specified in `F09Statement`. -/
theorem equality_gain (M : Matrix E L ℤ) (w : E → ℝ) (a B : L → ℝ)
    (shift : E → ℝ) (C β g : ℝ)
    (hw : ∀ e, 1 ≤ w e) (ha : ∀ l, 1 ≤ a l) (hB : ∀ l, 1 ≤ B l)
    (hC : 0 ≤ C) (hg : 0 ≤ g)
    {J : Type*} [Fintype J] (bands : J → ForestBand M w a) (lost : J → ℕ)
    (hwidth : ∀ j, g ≤ (bands j).upper - (bands j).lower)
    (hdisjoint : Pairwise fun i j => Disjoint
      (Set.Ioc (bands i).lower (bands i).upper)
      (Set.Ioc (bands j).lower (bands j).upper))
    (hlost : ∀ j, (bands j).forest.size - lost j ≤ (bands j).precise.card)
    (S : Finset (L → ℤ)) (p : (L → ℤ) → ℝ)
    (hS : ∀ x ∈ S, InSlabs M w a B shift x)
    (hp : ∀ x ∈ S, p x ≤ C ^ Fintype.card L *
      ∏ l, (a l)⁻¹ * (B l) ^ (-1 - β)) :
    (∃ D : Minor M, g * ∑ j, ((bands j).forest.size - lost j : ℕ) ≤ D.profit w a) ∧
    (∑ x ∈ S, p x ≤ (3 * C) ^ Fintype.card L *
      Real.exp (-(g * ∑ j, ((bands j).forest.size - lost j : ℕ))) *
      ∏ l, (B l) ^ (-β)) := by
  classical
  obtain ⟨D, hD⟩ := threshold_rank_minor_profit M w a
    (fun e => lt_of_lt_of_le zero_lt_one (hw e))
    (fun l => lt_of_lt_of_le zero_lt_one (ha l))
  have hprofit := (forest_bands_le_rankIntegral M w a g hg bands lost hwidth hdisjoint hlost).trans hD
  refine ⟨⟨D, hprofit⟩, (lattice_equality_gain M D w a B shift C β hw ha hB hC S p hS hp).trans ?_⟩
  apply mul_le_mul_of_nonneg_right
  · exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hprofit))
      (pow_nonneg (mul_nonneg (by norm_num) hC) _)
  · exact Finset.prod_nonneg (fun l _ => Real.rpow_nonneg
      (le_trans zero_le_one (hB l)) _)

#print axioms threshold_rank_minor_profit
#print axioms lattice_equality_gain
#print axioms forest_threshold_rank
#print axioms equality_gain
end CriticalFK.F09
