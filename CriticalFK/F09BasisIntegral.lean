import CriticalFK.F09AugmentedRank
import CriticalFK.F09RankIntegral

noncomputable section
open scoped BigOperators
open MeasureTheory Set
namespace CriticalFK.F09

/-- Integration of the pointwise basis bound. Endpoint ties have zero measure,
and finite interval indicators make every integral in the proof integrable. -/
theorem rankIntegral_le_basis_weight {E L : Type*} [Fintype E] [Fintype L]
    [DecidableEq E] (M : Matrix E L ℤ) (w : E → ℝ) (a : L → ℝ)
    (b : E → E ⊕ L)
    (hb : ((augmentedMatrix M).submatrix id b).det ≠ 0)
    (hmax : ∀ c : E → E ⊕ L, ((augmentedMatrix M).submatrix id c).det ≠ 0 →
      ∑ i, Sum.elim (fun e => Real.log (w e)) (fun l => Real.log (a l)) (c i) ≤
      ∑ i, Sum.elim (fun e => Real.log (w e)) (fun l => Real.log (a l)) (b i)) :
    rankIntegral M w a ≤
      (∑ i, Sum.elim (fun e => Real.log (w e)) (fun l => Real.log (a l)) (b i)) -
      ∑ e, Real.log (w e) := by
  classical
  let v : E ⊕ L → ℝ := Sum.elim (fun e => Real.log (w e)) (fun l => Real.log (a l))
  obtain ⟨lo, hlo⟩ := (Set.finite_range v).bddBelow
  have hrow (e : E) : lo ≤ Real.log (w e) := hlo ⟨Sum.inl e, rfl⟩
  have hbnd (i : E) : lo ≤ v (b i) := hlo ⟨b i, rfl⟩
  let f (i : E) : ℝ → ℝ := (Icc lo (v (b i))).indicator (fun _ => 1)
  let q (e : E) : ℝ → ℝ := (Ico lo (Real.log (w e))).indicator (fun _ => 1)
  have hf (i : E) : Integrable (f i) := by
    apply (integrable_indicator_iff measurableSet_Icc).mpr
    exact integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
  have hq (e : E) : Integrable (q e) := by
    apply (integrable_indicator_iff measurableSet_Ico).mpr
    exact integrableOn_const (by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top)
  have hfint (i : E) : ∫ t, f i t = v (b i) - lo := by
    dsimp [f]
    rw [integral_indicator_const (1 : ℝ) measurableSet_Icc]
    simp [Measure.real, Real.volume_Icc, sub_nonneg.mpr (hbnd i)]
  have hqint (e : E) : ∫ t, q e t = Real.log (w e) - lo := by
    dsimp [q]
    rw [integral_indicator_const (1 : ℝ) measurableSet_Ico]
    simp [Measure.real, Real.volume_Ico, sub_nonneg.mpr (hrow e)]
  have hle (t : ℝ) : (thresholdRank M w a t : ℝ) ≤ (∑ i, f i t) - ∑ e, q e t := by
    by_cases ht : lo ≤ t
    · have hfval : (∑ i, f i t) =
          ((Finset.univ.filter (fun i => t ≤ v (b i))).card : ℝ) := by
        simp [f, Set.indicator, ht, Finset.card_filter, Nat.cast_sum, -Finset.sum_boole]
      have hqval : (∑ e, q e t) =
          ((Finset.univ.filter (fun e => t < Real.log (w e))).card : ℝ) := by
        simp [q, Set.indicator, ht, Finset.card_filter, Nat.cast_sum, -Finset.sum_boole]
      rw [hfval, hqval]
      have h := augmented_threshold_rank_bound M w a b hb hmax t
      have h' : (thresholdRank M w a t : ℝ) +
          (Finset.univ.filter (fun e => t < Real.log (w e))).card ≤
          (Finset.univ.filter (fun i => t ≤ v (b i))).card := by exact_mod_cast h
      linarith
    · have hz := thresholdRank_eq_zero_below M w a lo t hrow (lt_of_not_ge ht)
      simp [f, q, ht, hz]
  calc rankIntegral M w a ≤ ∫ t, (∑ i, f i t) - ∑ e, q e t :=
        integral_mono (integrable_thresholdRank M w a)
          ((integrable_finsetSum _ (fun i _ => hf i)).sub
            (integrable_finsetSum _ (fun e _ => hq e))) hle
    _ = (∑ i, (v (b i) - lo)) - ∑ e, (Real.log (w e) - lo) := by
      rw [integral_sub (integrable_finsetSum _ (fun i _ => hf i))
        (integrable_finsetSum _ (fun e _ => hq e)),
        integral_finsetSum _ (fun i _ => hf i), integral_finsetSum _ (fun e _ => hq e)]
      simp_rw [hfint, hqint]
    _ = _ := by simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]; ring

#print axioms rankIntegral_le_basis_weight
end CriticalFK.F09
