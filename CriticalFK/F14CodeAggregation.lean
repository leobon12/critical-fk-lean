import CriticalFK.F14TotalNormalization
import CriticalFK.F14RunKernel
import CriticalFK.F10DiskFixedPoint

namespace CriticalFK.F14
open scoped ENNReal

noncomputable def codeAggregate (w : DiskCode → ℝ≥0∞) (p : ℕ) : ℝ≥0∞ :=
  ∑' d, if d.perimeter = p then w d else 0

theorem codeAggregate_test (w : DiskCode → ℝ≥0∞) (H : ℕ → ℝ≥0∞) :
    (∑' d, w d * H d.perimeter) = ∑' p, codeAggregate w p * H p :=
  (tsum_pushforward w DiskCode.perimeter H).symm

theorem codeAggregate_pair (w : DiskCode → ℝ≥0∞) (H : ℕ → ℕ → ℝ≥0∞) :
    (∑' a, ∑' b, w a * w b * H a.perimeter b.perimeter) =
      ∑' i, ∑' j, codeAggregate w i * codeAggregate w j * H i j := by
  have hinner (a : DiskCode) :
      (∑' b, w a * w b * H a.perimeter b.perimeter) =
        ∑' j, w a * codeAggregate w j * H a.perimeter j := by
    simp only [mul_assoc, ENNReal.tsum_mul_left]
    rw [codeAggregate_test w (H a.perimeter)]
  simp_rw [hinner]
  rw [ENNReal.tsum_comm]
  have houter (j : ℕ) :
      (∑' a, w a * codeAggregate w j * H a.perimeter j) =
        ∑' i, codeAggregate w i * codeAggregate w j * H i j := by
    simp only [mul_right_comm (w _) (codeAggregate w j), ENNReal.tsum_mul_right]
    rw [codeAggregate_test w (fun i => H i j)]
    simp only [← ENNReal.tsum_mul_right, mul_right_comm]
  simp_rw [houter]
  rw [ENNReal.tsum_comm]

theorem codeAggregate_bridge (w : DiskCode → ℝ≥0∞) (p : ℕ) (hp : 0 < p) :
    (∑' a, ∑' b, if (DiskCode.bridge a b).perimeter = p then
      diskLayer w (.bridge a b) else 0) =
      (8 : ℝ≥0∞)⁻¹ * ∑ i ∈ Finset.range (p - 1),
        codeAggregate w i * codeAggregate w (p - 2 - i) := by
  have he (a b : DiskCode) :
      (if (DiskCode.bridge a b).perimeter = p then diskLayer w (.bridge a b) else 0) =
      (8 : ℝ≥0∞)⁻¹ * (w a * w b *
        (if a.perimeter + b.perimeter + 2 = p then 1 else 0)) := by
    simp only [DiskCode.perimeter, diskLayer]
    split_ifs <;> simp_all [mul_assoc]
  simp_rw [he, ENNReal.tsum_mul_left]
  rw [codeAggregate_pair w (fun i j => if i + j + 2 = p then 1 else 0)]
  congr 1
  rw [tsum_eq_sum (s := Finset.range (p - 1))]
  · apply Finset.sum_congr rfl
    intro i hi
    have hi' := Finset.mem_range.mp hi
    rw [tsum_eq_single (p - 2 - i)]
    · simp [show i + (p - 2 - i) + 2 = p by omega]
    · intro j hj
      simp [show i + j + 2 ≠ p by omega]
  · intro i hi
    have hi' : p - 1 ≤ i := Nat.le_of_not_gt (by simpa using hi)
    have hj (j : ℕ) : i + j + 2 ≠ p := by omega
    simp only [hj, if_false, mul_zero, tsum_zero]

theorem codeAggregate_ring (w : DiskCode → ℝ≥0∞) (p : ℕ) (hp : 0 < p)
    (s : Side) (ns : List ℕ) :
    (∑' a, ∑' b, ∑' q, if (DiskCode.ring q s ns a b).perimeter = p then
      diskLayer w (.ring q s ns a b) else 0) =
      if 0 < ns.length then (8 : ℝ≥0∞)⁻¹ * runWeight ns *
        codeAggregate w ns.sum * codeAggregate w (p + ns.length - 2) else 0 := by
  have hq (a b : DiskCode) :
      (∑' q, if (DiskCode.ring q s ns a b).perimeter = p then
        diskLayer w (.ring q s ns a b) else 0) = diskLayer w (.ring p s ns a b) := by
    change (∑' q, if q = p then diskLayer w (.ring q s ns a b) else 0) = _
    simp
  simp_rw [hq]
  by_cases hl : 0 < ns.length
  · rw [if_pos hl]
    have he (a b : DiskCode) : diskLayer w (.ring p s ns a b) =
        (8 : ℝ≥0∞)⁻¹ * runWeight ns *
          (if a.perimeter = ns.sum then w a else 0) *
          (if b.perimeter = p + ns.length - 2 then w b else 0) := by
      have hc : RingCompatible p ns a b ↔
          a.perimeter = ns.sum ∧ b.perimeter = p + ns.length - 2 := by
        unfold RingCompatible
        omega
      simp only [diskLayer, hc]
      split_ifs <;> simp_all
    simp_rw [he, ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
    rw [ENNReal.tsum_mul_left]
    rfl
  · have hc (a b : DiskCode) : ¬ RingCompatible p ns a b := by
      intro h; exact hl h.2.1
    simp [diskLayer, hc, hl]

theorem runWeight_joint_test (H : ℕ → ℕ → ℝ≥0∞) :
    (∑' ns : List ℕ, if 0 < ns.length then runWeight ns * H (ns.length - 1) ns.sum
      else 0) = ∑' k, ∑' j, (F10.nbKernel k j : ℝ≥0∞) * H k j := by
  have he : (∑' k, ∑' ns, runLaw (k + 1) ns * H k ns.sum) =
      ∑' ns : List ℕ, if 0 < ns.length then runWeight ns * H (ns.length - 1) ns.sum
        else 0 := by
    rw [ENNReal.tsum_comm]
    apply tsum_congr
    intro ns
    by_cases hl : 0 < ns.length
    · rw [if_pos hl, tsum_eq_single (ns.length - 1)]
      · rw [runLaw_eq, if_pos (by omega)]
      · intro k hk
        rw [runLaw_eq, if_neg (by omega), zero_mul]
    · have hn (k : ℕ) : ns.length ≠ k + 1 := by omega
      simp [runLaw_eq, hn, hl]
  rw [← he]
  apply tsum_congr
  intro k
  exact runLaw_sum_test k (H k)

end CriticalFK.F14
