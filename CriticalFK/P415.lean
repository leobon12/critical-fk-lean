import CriticalFK.F10RangeBins
import CriticalFK.F09Proofs
import CriticalFK.S22StatementsEquality

/-! P415. Five general statements of Section 11.4 (pp. 204–206), without hypotheses.
The sixth, E11.12, is in `P415Mass`. -/
noncomputable section
open scoped ENNReal BigOperators
open MeasureTheory
namespace CriticalFK.P415
open CriticalFK.F10 CriticalFK.S22

/-- U11.4a, p. 204. -/
theorem U11_4a_of : CriticalFK.S22.U11_4a := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro l r h
    have hc : ((middleChunk l r).card : ℤ) =
        (l + 5 * (r - l) / 8) - (l + (3 * (r - l) + 7) / 8) := by
      rw [middleChunk, Int.card_Ico, Int.toNat_of_nonneg (by omega)]
    refine ⟨?_, ?_, ?_⟩
    · have h1 : r - l ≤ 8 * ((middleChunk l r).card : ℤ) := by omega
      have h2 : ((r : ℝ) - l) ≤ 8 * ((middleChunk l r).card : ℝ) := by exact_mod_cast h1
      linarith
    · have h1 : 2 * ((middleChunk l r).card : ℤ) ≤ r - l := by omega
      have h2 : 2 * ((middleChunk l r).card : ℝ) ≤ (r : ℝ) - l := by exact_mod_cast h1
      linarith
    · intro q hq
      rw [middleChunk, Finset.mem_Ico] at hq
      omega
  · intro l r l' r' h
    rw [Finset.disjoint_left]
    intro q hq hq'
    rw [middleChunk, Finset.mem_Ico] at hq hq'
    omega
  · intro n a k
    exact (Set.to_countable _).measurableSet
  · intro n w
    have h0 : partialSum w 0 = 0 := by simp [partialSum]
    have h1 : (partialSum w n - partialSum w 0).natAbs ≤
        (Finset.range (n + 1)).sup fun t =>
          (Finset.range (n + 1)).sup fun u => (partialSum w t - partialSum w u).natAbs :=
      (Finset.le_sup (f := fun u => (partialSum w n - partialSum w u).natAbs)
        (Finset.mem_range.mpr (Nat.succ_pos n))).trans
      (Finset.le_sup (f := fun t => (Finset.range (n + 1)).sup fun u =>
        (partialSum w t - partialSum w u).natAbs) (Finset.mem_range.mpr (Nat.lt_succ_self n)))
    rw [h0, sub_zero] at h1
    rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
    unfold F10.oscillation
    exact_mod_cast h1

/-- E11.13, p. 205. -/
theorem E11_13_of : CriticalFK.S22.E11_13 :=
  fun _ _ M w a hw ha => F09.threshold_rank_minor_profit M w a hw ha

theorem card_window (c r : ℝ) (hr : 0 ≤ r) :
    ((F09.intWindow c r).card : ℝ) ≤ 2 * r + 1 := by
  rw [F09.intWindow, Int.card_Icc]
  have hlo := Int.le_ceil (c - r)
  have hhi := Int.floor_le (c + r)
  rcases le_total 0 (⌊c + r⌋ + 1 - ⌈c - r⌉) with h | h
  · have h' : (((⌊c + r⌋ + 1 - ⌈c - r⌉).toNat : ℤ) : ℝ) =
        ((⌊c + r⌋ + 1 - ⌈c - r⌉ : ℤ) : ℝ) := by rw [Int.toNat_of_nonneg h]
    rw [Int.cast_natCast] at h'
    rw [h']
    push_cast
    linarith
  · rw [Int.toNat_of_nonpos h]
    push_cast
    linarith

/-- U11.4c, p. 206. -/
theorem U11_4c_of : CriticalFK.S22.U11_4c := by
  intro k A hA
  have hinj : Function.Injective A.mulVec := Matrix.mulVec_injective_of_det_ne_zero hA
  refine ⟨hinj, ?_⟩
  intro w b S hw hS
  have hc : S.card ≤ (Fintype.piFinset fun i => F09.intWindow (b i) (w i)).card := by
    apply Finset.card_le_card_of_injOn A.mulVec
    · intro x hx
      exact Fintype.mem_piFinset.mpr fun i => F09.mem_intWindow (hS x hx i)
    · exact hinj.injOn
  calc (S.card : ℝ) ≤ ∏ i, ((F09.intWindow (b i) (w i)).card : ℝ) := by
        exact_mod_cast hc.trans_eq (Fintype.card_piFinset _)
    _ ≤ _ := Finset.prod_le_prod₀ (by intros; positivity)
        (fun i _ => card_window _ _ (hw i))

/-- U11.4d, p. 206. -/
theorem U11_4d_of : CriticalFK.S22.U11_4d :=
  fun _ _ M w a F t ht => F09.forest_threshold_rank M w a F t ht

/-- E11.14, p. 206, the comparison of the signed and the positive sums. -/
theorem SignedRankGain_of : CriticalFK.S22.SignedRankGain := by
  intro h g v c l hg
  apply mul_le_mul_of_nonneg_left _ hg
  apply Finset.sum_le_sum
  intro j _
  have h1 : (v j : ℤ) - c j - l j ≤ ((v j - c j - l j : ℕ) : ℤ) := by omega
  exact_mod_cast h1

#print axioms U11_4a_of
#print axioms E11_13_of
#print axioms U11_4c_of
#print axioms U11_4d_of
#print axioms SignedRankGain_of
end CriticalFK.P415
