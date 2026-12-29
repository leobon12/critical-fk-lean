import CriticalFK.S03StatementsCombinatorics
import CriticalFK.S03Witnesses
import CriticalFK.F10DiskFixedPoint

noncomputable section
open scoped ENNReal BigOperators
namespace CriticalFK.P75
open S03

lemma X_pos : 0 < X := by unfold X; positivity
lemma cStar_pos : 0 < cStar := by unfold cStar F03.cStar; positivity
lemma cStar_sq : cStar^2 = 8 := Real.sq_sqrt (by norm_num)
lemma cStar_mul_X : cStar * X = 1/2 := by
  have hs : Real.sqrt (8 : ℝ) = 2 * Real.sqrt 2 := by
    rw [show (8 : ℝ) = 2^2 * 2 by norm_num, Real.sqrt_mul (by positivity),
      Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  unfold cStar F03.cStar X
  rw [hs]
  field_simp
  norm_num

lemma F_zero (x : ℝ) : F 0 x = 1 := by simp [F, diskPartition_zero]
lemma F_nonneg (p : ℕ) (x : ℝ) : 0 ≤ F p x := ENNReal.toReal_nonneg
lemma g_nonneg (p : ℕ) (x : ℝ) : 0 ≤ g p x := ENNReal.toReal_nonneg

/-- The real half of E3.3 already rules out the infinite-toReal junk value at p=2. -/
lemma F_two_ge_one (hr : S03.E3_3) {x : ℝ} (hx : 0 ≤ x) (hX : x ≤ X) :
    1 ≤ F 2 x := by
  have he := hr.2 2 (by norm_num) x hx hX
  norm_num [F_zero, Finset.sum_range_succ] at he
  have hn : 0 ≤ ∑' j : ℕ, g (j+1) x * F (2+j-1) x :=
    tsum_nonneg (fun j => mul_nonneg (g_nonneg _ _) (F_nonneg _ _))
  norm_num at hn
  linarith

lemma gasketWeight_pos {j : ℕ} (hj : 0 < j) {x : ℝ} (hx : 0 < x) :
    0 < gasketWeight j x := by
  simp only [gasketWeight, Nat.ne_of_gt hj, ↓reduceIte]
  apply ENNReal.mul_pos (by norm_num)
  apply ne_of_gt
  apply lt_of_lt_of_le _ (ENNReal.le_tsum 0)
  simp only [Nat.add_zero, Nat.choose_zero_right, Nat.cast_one, one_mul,
    diskPartition_zero, mul_one]
  exact ENNReal.pow_pos (ENNReal.ofReal_pos.mpr hx) _

/-- An infinite positive-perimeter disk sum would force the p=2 sum to be infinite. -/
theorem diskPartition_ne_top_of_recursion (hr : S03.E3_3) {x : ℝ}
    (hx : 0 < x) (hX : x ≤ X) (p : ℕ) : diskPartition p x ≠ ⊤ := by
  have hf2 : diskPartition 2 x ≠ ⊤ := by
    intro hi
    have hp := F_two_ge_one hr hx.le hX
    norm_num [F, hi] at hp
  by_cases hp : p = 0
  · simp [hp, diskPartition_zero]
  have hp1 : 1 ≤ p := Nat.one_le_iff_ne_zero.mpr hp
  have he := hr.1 2 (by norm_num) x hx.le
  have hle : gasketWeight p x * diskPartition p x ≤ diskPartition 2 x := by
    rw [he]
    have ht := ENNReal.le_tsum (f := fun j : ℕ =>
      gasketWeight (j+1) x * diskPartition (2+j-1) x) (p-1)
    have hpa : p - 1 + 1 = p := by omega
    have hpb : 2 + (p-1) - 1 = p := by omega
    simpa only [hpa, hpb] using ht.trans (le_add_left le_rfl)
  exact (ENNReal.lt_top_of_mul_ne_top_right (ne_top_of_le_ne_top hf2 hle)
    (gasketWeight_pos (by omega) hx).ne').ne

lemma diskPartition_one_pos (hr : S03.E3_3) {x : ℝ} (hx : 0 < x) :
    0 < diskPartition 1 x := by
  have he := hr.1 1 (by norm_num) x hx.le
  have ht := ENNReal.le_tsum (f := fun j : ℕ =>
    gasketWeight (j+1) x * diskPartition (1+j-1) x) 0
  simp only [Nat.zero_add, Nat.add_zero, Nat.sub_self, diskPartition_zero, mul_one] at ht
  apply lt_of_lt_of_le (gasketWeight_pos (by norm_num : 0 < 1) hx)
  rw [he]
  exact ht.trans (le_add_left le_rfl)

theorem diskPartition_pos_of_recursion (hr : S03.E3_3) {x : ℝ}
    (hx : 0 < x) (p : ℕ) : 0 < diskPartition p x := by
  induction p using Nat.strong_induction_on with
  | h p ih =>
    by_cases hp0 : p = 0
    · simp [hp0, diskPartition_zero]
    by_cases hp1 : p = 1
    · simpa [hp1] using diskPartition_one_pos hr hx
    have hp : 2 ≤ p := by omega
    have he := hr.1 p (by omega) x hx.le
    have ht : diskPartition (p-2) x ≤
        ∑ i ∈ Finset.range (p-1), diskPartition i x * diskPartition (p-2-i) x := by
      simpa only [diskPartition_zero, Nat.sub_zero, one_mul] using
        Finset.single_le_sum (f := fun i => diskPartition i x * diskPartition (p-2-i) x)
          (fun _ _ => zero_le) (show 0 ∈ Finset.range (p-1) by simp; omega)
    rw [he]
    exact (ih (p-2) (by omega)).trans_le (ht.trans (le_add_right le_rfl))

theorem critical_finite_positive_of_recursion (hr : S03.E3_3) (p : ℕ) :
    0 < diskPartition p X ∧ diskPartition p X ≠ ⊤ ∧ 0 < f p := by
  have hp := diskPartition_pos_of_recursion hr X_pos p
  have hf := diskPartition_ne_top_of_recursion hr X_pos le_rfl p
  refine ⟨hp, hf, mul_pos (zpow_pos cStar_pos _) ?_⟩
  exact ENNReal.toReal_pos hp.ne' hf

end CriticalFK.P75
