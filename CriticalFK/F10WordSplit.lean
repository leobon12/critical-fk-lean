import CriticalFK.F10Landing

/-! Splitting a lattice word while retaining its endpoint constraint. -/
noncomputable section
open scoped ENNReal BigOperators
namespace CriticalFK.F10

theorem wordMass_mono_weight {q p : ℤ → ℝ≥0∞} (h : ∀ z, q z ≤ p z)
    (n : ℕ) (E : (Fin n → ℤ) → Prop) : wordMass q n E ≤ wordMass p n E := by
  classical
  apply ENNReal.tsum_le_tsum
  intro v
  split_ifs
  · exact Finset.prod_le_prod' (fun i _ => h (v i))
  · rfl

theorem wordMass_or_le (q : ℤ → ℝ≥0∞) (n : ℕ)
    (E F : (Fin n → ℤ) → Prop) :
    wordMass q n (fun v => E v ∨ F v) ≤ wordMass q n E + wordMass q n F := by
  classical
  unfold wordMass
  rw [← ENNReal.tsum_add]
  apply ENNReal.tsum_le_tsum
  intro v
  by_cases he : E v <;> by_cases hf : F v <;> simp [he, hf]

theorem wordWeight_append (q : ℤ → ℝ≥0∞) {m n : ℕ} (u : Fin m → ℤ) (v : Fin n → ℤ) :
    wordWeight q (Fin.append u v) = wordWeight q u * wordWeight q v := by
  simp [wordWeight, Fin.prod_univ_add]

theorem partialSum_append_end {m n : ℕ} (u : Fin m → ℤ) (v : Fin n → ℤ) :
    partialSum (Fin.append u v) (m + n) = partialSum u m + partialSum v n := by
  simp [partialSum_end, Fin.sum_univ_add]

theorem wordMass_append (q : ℤ → ℝ≥0∞) (m n : ℕ)
    (E : (Fin (m + n) → ℤ) → Prop) [DecidablePred E] :
    wordMass q (m + n) E = ∑' u : Fin m → ℤ, ∑' v : Fin n → ℤ,
      if E (Fin.append u v) then wordWeight q u * wordWeight q v else 0 := by
  classical
  unfold wordMass
  rw [← (Fin.appendEquiv m n).tsum_eq, ENNReal.tsum_prod']
  apply tsum_congr
  intro u
  apply tsum_congr
  intro v
  simp [Fin.appendEquiv, wordWeight_append]

theorem endpoint_split_left (q : ℤ → ℝ≥0∞) (m n : ℕ) (y : ℤ)
    (E : (Fin m → ℤ) → Prop) (B : ℝ≥0∞)
    (hB : ∀ z : ℤ, wordMass q n (fun v => partialSum v n = z) ≤ B) :
    wordMass q (m + n) (fun w => partialSum w (m + n) = y ∧
      E (fun i => w (Fin.castAdd n i))) ≤ B * wordMass q m E := by
  classical
  rw [wordMass_append, wordMass, ← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro u
  simp only [partialSum_append_end, Fin.append_left]
  by_cases he : E u
  · simp only [he, and_true, ite_true]
    have hsum : (∑' v : Fin n → ℤ,
        if partialSum u m + partialSum v n = y then wordWeight q u * wordWeight q v else 0) =
        wordWeight q u * wordMass q n (fun v => partialSum v n = y - partialSum u m) := by
      rw [wordMass, ← ENNReal.tsum_mul_left]
      apply tsum_congr
      intro v
      have hh : partialSum u m + partialSum v n = y ↔ partialSum v n = y - partialSum u m := by omega
      by_cases h : partialSum u m + partialSum v n = y
      · rw [if_pos h, if_pos (hh.mp h)]
      · have h' := mt hh.mpr h
        simp only [h, h', ite_false, mul_zero, zero_mul]
    rw [hsum]
    simpa only [mul_comm] using mul_le_mul' le_rfl (hB (y - partialSum u m))
  · simp [he]

theorem endpoint_split_right (q : ℤ → ℝ≥0∞) (m n : ℕ) (y : ℤ)
    (E : (Fin n → ℤ) → Prop) (B : ℝ≥0∞)
    (hB : ∀ z : ℤ, wordMass q m (fun v => partialSum v m = z) ≤ B) :
    wordMass q (m + n) (fun w => partialSum w (m + n) = y ∧
      E (fun i => w (Fin.natAdd m i))) ≤ B * wordMass q n E := by
  classical
  rw [wordMass_append, ENNReal.tsum_comm, wordMass, ← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro v
  simp only [partialSum_append_end, Fin.append_right]
  by_cases he : E v
  · simp only [he, and_true, ite_true]
    have hsum : (∑' u : Fin m → ℤ,
        if partialSum u m + partialSum v n = y then wordWeight q u * wordWeight q v else 0) =
        wordMass q m (fun u => partialSum u m = y - partialSum v n) * wordWeight q v := by
      rw [wordMass, ← ENNReal.tsum_mul_right]
      apply tsum_congr
      intro u
      have hh : partialSum u m + partialSum v n = y ↔ partialSum u m = y - partialSum v n := by omega
      by_cases h : partialSum u m + partialSum v n = y
      · rw [if_pos h, if_pos (hh.mp h)]
      · have h' := mt hh.mpr h
        simp only [h, h', ite_false, mul_zero, zero_mul]
    rw [hsum]
    exact mul_le_mul' (hB (y - partialSum v n)) le_rfl
  · simp [he]

theorem partialSum_append_left {m n : ℕ} (u : Fin m → ℤ) (v : Fin n → ℤ)
    {t : ℕ} (ht : t ≤ m) : partialSum (Fin.append u v) t = partialSum u t := by
  unfold partialSum
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right, Fin.val_castAdd, Fin.val_natAdd]
  have hzero : (∑ i : Fin n, if m + i.val < t then v i else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    rw [if_neg (by omega)]
  rw [hzero, add_zero]

theorem partialSum_append_right {m n : ℕ} (u : Fin m → ℤ) (v : Fin n → ℤ)
    (t : ℕ) : partialSum (Fin.append u v) (m + t) = partialSum u m + partialSum v t := by
  unfold partialSum
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right, Fin.val_castAdd, Fin.val_natAdd,
    Nat.add_lt_add_iff_left]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  rw [if_pos (by omega), if_pos i.isLt]

end CriticalFK.F10
