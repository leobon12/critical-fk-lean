import CriticalFK.P72Bijection
import CriticalFK.P72Dual
import CriticalFK.P72Core

/-! The coefficients of the disks of perimeter two, and E3.2 from Tutte's
correspondence once the critical disk sum is known to be finite. -/
noncomputable section
open scoped Classical ENNReal
namespace CriticalFK.P72
open ST1 S03

theorem coefficient_zero : diskCoefficient 2 0 = 1 := by
  unfold diskCoefficient
  rw [tsum_eq_single bridgeDisk]
  · rw [ite_eq_left bridgeDisk_volume, (volume_zero_unique bridgeDisk_volume).2, pow_zero]
  · intro D hD
    exact ite_eq_right fun h => hD (volume_zero_unique h).1

theorem coefficient_pos (ht : CriticalFK.S03.U3_tutte) (N : ℕ) (hN : 0 < N) :
    diskCoefficient 2 N = ∑' n : ℕ+, if 2 * (n : ℕ) = N then
      ENNReal.ofReal (S03.Z n / 2) else 0 := by
  obtain ⟨e, he⟩ := exists_bijection ht
  let g : Disk 2 → ℝ≥0∞ := fun D => if diskVolume D = N then 2 ^ diskLoops D else 0
  have h1 : ∑' D : {D : Disk 2 // 0 < diskVolume D}, g D.1 = ∑' D, g D := by
    refine tsum_subtype_eq_of_support_subset (s := {D : Disk 2 | 0 < diskVolume D}) fun D hD => ?_
    by_contra h
    have h0 : diskVolume D = 0 := by simpa using h
    exact hD (ite_eq_right (by omega))
  change ∑' D, g D = _
  rw [← h1, ← e.symm.tsum_eq, ENNReal.tsum_sigma']
  refine tsum_congr fun n => ?_
  have hg : ∀ M, g (e.symm ⟨n, M⟩).1 = if 2 * (n : ℕ) = N then
      (2 : ℝ≥0∞) ^ ell (representative M.1).1.val (representative M.1).2 else 0 := by
    intro M
    have h2 := he (e.symm ⟨n, M⟩)
    rw [Equiv.apply_symm_apply] at h2
    simp only [g, h2.1, h2.2]
  simp only [hg]
  by_cases hn : 2 * (n : ℕ) = N
  · simp only [hn, ite_true]
    have h3 : ∑' M : {M : ST1.F n // (ST1.root n).1 ∈ (ST1.representative M).2},
        (2 : ℝ≥0∞) ^ ell (representative M.1).1.val (representative M.1).2 =
        ∑ M : ST1.F n, ENNReal.ofReal ((occ (representative M) : ℚ) : ℝ) := by
      refine (tsum_subtype {M : ST1.F n | (ST1.root n).1 ∈ (ST1.representative M).2}
        (fun M => (2 : ℝ≥0∞) ^ ell (representative M).1.val (representative M).2)).trans ?_
      rw [tsum_fintype]
      refine Finset.sum_congr rfl fun M _ => ?_
      rw [Set.indicator_apply]
      by_cases h : (ST1.root n).1 ∈ (ST1.representative M).2
      · rw [ite_eq_left (by exact h), occ, ite_eq_left h, wt, weight]
        push_cast
        rw [ENNReal.ofReal_pow (by norm_num)]; norm_num
      · rw [ite_eq_right (by exact h), occ, ite_eq_right h]; simp
    rw [h3, ← ENNReal.ofReal_sum_of_nonneg, ← occupied_half, Rat.cast_sum]
    intro M _
    have : (0 : ℚ) ≤ occ (representative M) := by
      unfold occ wt; split <;> positivity
    exact_mod_cast this
  · simp only [hn, ite_false, tsum_zero]

theorem coefficient_even (ht : CriticalFK.S03.U3_tutte) (n : ℕ) (hn : 0 < n) :
    diskCoefficient 2 (2*n) = ENNReal.ofReal (S03.Z n / 2) := by
  rw [coefficient_pos ht _ (by omega), tsum_eq_single ⟨n, hn⟩]
  · exact ite_eq_left rfl
  · intro m hm
    refine ite_eq_right fun h => hm (PNat.eq ?_)
    change (m : ℕ) = n; omega

theorem coefficient_odd (ht : CriticalFK.S03.U3_tutte) (n : ℕ) :
    diskCoefficient 2 (2*n+1) = 0 := by
  rw [coefficient_pos ht _ (by omega), ENNReal.tsum_eq_zero]
  intro m; exact ite_eq_right (by omega)

/-- The even power series, as an extended sum. -/
theorem partition_even (ht : CriticalFK.S03.U3_tutte) (x : ℝ) (hx : 0 ≤ x) :
    diskPartition 2 x = 1 + ∑' n : ℕ, ENNReal.ofReal (S03.Z n / 2 * x^(2*n)) := by
  rw [diskPartition_series, ← tsum_even_add_odd ENNReal.summable ENNReal.summable]
  simp only [coefficient_odd ht, zero_mul, tsum_zero, add_zero]
  have h1 : (1 : ℝ≥0∞) = ∑' n : ℕ, if n = 0 then 1 else 0 := (tsum_ite_eq 0 (fun _ => (1 : ℝ≥0∞))).symm
  rw [h1, ← ENNReal.tsum_add]
  refine tsum_congr fun n => ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [mul_zero, coefficient_zero]; simp [S03.Z]
  · rw [coefficient_even ht n hn, ite_eq_right hn.ne', zero_add,
      ENNReal.ofReal_mul (by have := Z_nonneg n; linarith), ENNReal.ofReal_pow hx]

theorem partition_real (ht : CriticalFK.S03.U3_tutte) (x : ℝ) (hx : 0 ≤ x)
    (hf : diskPartition 2 x ≠ ⊤) : S03.F 2 x = 1 + (1/2)*∑' n : ℕ, S03.Z n * x^(2*n) := by
  have h := partition_even ht x hx
  have h0 : ∀ n : ℕ, 0 ≤ S03.Z n / 2 * x^(2*n) := fun n => by
    have := Z_nonneg n; positivity
  have h1 : ∑' n : ℕ, ENNReal.ofReal (S03.Z n / 2 * x^(2*n)) ≠ ⊤ :=
    ne_top_of_le_ne_top hf (h ▸ le_add_self)
  rw [S03.F, h, ENNReal.toReal_add ENNReal.one_ne_top h1, ENNReal.toReal_one,
    ENNReal.tsum_toReal_eq (fun _ => ENNReal.ofReal_ne_top), ← tsum_mul_left]
  congr 1
  refine tsum_congr fun n => ?_
  rw [ENNReal.toReal_ofReal (h0 n)]; ring

theorem partition_mono (p : ℕ) {x y : ℝ} (h : x ≤ y) : diskPartition p x ≤ diskPartition p y := by
  unfold diskPartition diskWeight
  exact ENNReal.tsum_le_tsum fun D => by gcongr

/-- All of E3.2, with the critical finiteness as the one remaining input. -/
theorem E3_2_of_finite (ht : CriticalFK.S03.U3_tutte) (hf : diskPartition 2 X ≠ ⊤) :
    CriticalFK.S03.E3_2 :=
  ⟨exists_bijection ht, coefficient_zero, coefficient_even ht, coefficient_odd ht,
    fun x hx hX => partition_real ht x hx (ne_top_of_le_ne_top hf (partition_mono 2 hX))⟩

/-- The finiteness is not only sufficient but necessary. -/
theorem finite_of_E3_2 (h : CriticalFK.S03.E3_2) : diskPartition 2 X ≠ ⊤ := by
  intro ht
  have h1 := h.2.2.2.2 X X_pos.le le_rfl
  have h2 : 0 ≤ ∑' n : ℕ, S03.Z n * X^(2*n) :=
    tsum_nonneg fun n => mul_nonneg (Z_nonneg n) (pow_nonneg X_pos.le _)
  rw [S03.F, ht, ENNReal.toReal_top] at h1; linarith

#print axioms E3_2_of_finite
end CriticalFK.P72
