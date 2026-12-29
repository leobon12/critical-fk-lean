import CriticalFK.F09Definitions

noncomputable section
open scoped BigOperators
namespace CriticalFK.F09

/-- The logarithmic band-width identity used at the end of Proposition 11.10.
Take `c = 2 / π²`, `s = r(j+1)`, and `R*s = r(j)`. -/
theorem log_scale_band (c R s : ℝ) (hc : 0 < c) (hR : 1 ≤ R) (hs : 1 < s) :
    (Real.log (c * (R * s) * Real.log (R * s)) - Real.log (c * s * Real.log s) =
      Real.log R + Real.log (Real.log (R * s) / Real.log s)) ∧
    Real.log R ≤ Real.log (c * (R * s) * Real.log (R * s)) -
      Real.log (c * s * Real.log s) := by
  have hRp : 0 < R := lt_of_lt_of_le zero_lt_one hR
  have hsp : 0 < s := lt_trans zero_lt_one hs
  have hsr : s ≤ R * s := by nlinarith
  have hRsr : 1 < R * s := hs.trans_le hsr
  have hl := Real.log_pos hs
  have hlR := Real.log_pos hRsr
  have heq : Real.log (c * (R * s) * Real.log (R * s)) -
      Real.log (c * s * Real.log s) =
      Real.log R + Real.log (Real.log (R * s) / Real.log s) := by
    rw [Real.log_mul (mul_pos hc (mul_pos hRp hsp)).ne' hlR.ne',
      Real.log_mul (mul_pos hc hsp).ne' hl.ne',
      Real.log_mul hc.ne' (mul_pos hRp hsp).ne', Real.log_mul hc.ne' hsp.ne',
      Real.log_div hlR.ne' hl.ne', Real.log_mul hRp.ne' hsp.ne']
    ring
  refine ⟨heq, ?_⟩
  rw [heq]
  have hratio : 1 ≤ Real.log (R * s) / Real.log s :=
    (one_le_div hl).mpr (Real.log_le_log hsp hsr)
  linarith [Real.log_nonneg hratio]

/-- A chunk at least as long as a scale has at least its displacement scale. -/
theorem displacement_scale_mono (c s r : ℝ) (hc : 0 ≤ c) (hs : 1 ≤ s) (hsr : s ≤ r) :
    c * s * Real.log s ≤ c * r * Real.log r := by
  have hsp : 0 < s := lt_of_lt_of_le zero_lt_one hs
  exact mul_le_mul (mul_le_mul_of_nonneg_left hsr hc)
    (Real.log_le_log hsp hsr) (Real.log_nonneg hs)
    (mul_nonneg hc (hsp.le.trans hsr))

/-- Counting imprecise forest rows costs at most the total number of imprecise
rows. This supplies `hlost` in `equality_gain` when all precise forest edges
are retained, as in the paper. -/
theorem imprecise_row_loss {E L : Type*} [Fintype E] [Fintype L]
    (M : Matrix E L ℤ) (w : E → ℝ) (a : L → ℝ) (F : ForestBand M w a)
    (hprecise : ∀ i, Real.log (w (F.row i)) ≤ F.lower → i ∈ F.precise) :
    F.forest.size - (Finset.univ.filter (fun e => F.lower < Real.log (w e))).card ≤
      F.precise.card := by
  classical
  have hc : (Finset.univ \ F.precise).card ≤
      (Finset.univ.filter (fun e => F.lower < Real.log (w e))).card := by
    apply Finset.card_le_card_of_injOn F.row
    · intro i hi
      have hnot : i ∉ F.precise := (Finset.mem_sdiff.mp hi).2
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_univ _, lt_of_not_ge (fun h => hnot (hprecise i h))⟩
    · exact F.row.injective.injOn
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _)] at hc
  simp only [Finset.card_univ, Fintype.card_fin] at hc
  omega

/-- Natural subtraction gives at least the paper's signed summand, including
levels with a negative `v-c-l` contribution. -/
theorem signed_gain_le_truncated {J : Type*} [Fintype J] (k lost : J → ℕ)
    (g : ℝ) (hg : 0 ≤ g) :
    g * ∑ j, ((k j : ℝ) - lost j) ≤ g * ∑ j, (k j - lost j : ℕ) := by
  apply mul_le_mul_of_nonneg_left _ hg
  rw [Nat.cast_sum]
  apply Finset.sum_le_sum
  intro j _
  by_cases h : lost j ≤ k j
  · rw [Nat.cast_sub h]
  · have h' : k j ≤ lost j := Nat.le_of_lt (Nat.lt_of_not_ge h)
    rw [Nat.sub_eq_zero_of_le h']
    have : (k j : ℝ) ≤ lost j := by exact_mod_cast h'
    simpa using sub_nonpos.mpr this

end CriticalFK.F09
