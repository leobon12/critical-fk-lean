import CriticalFK.F14Pointing
import CriticalFK.F14OneStep

namespace CriticalFK.F14
open scoped ENNReal

/-- Count vertices reached before depth `n`. The point code has one vertex. -/
def DiskCode.leavesThrough : ℕ → DiskCode → ℕ
  | _, .point => 1
  | 0, _ => 0
  | n + 1, .bridge a b => a.leavesThrough n + b.leavesThrough n
  | n + 1, .ring _ _ _ a b => a.leavesThrough n + b.leavesThrough n

theorem leavesThrough_full (d : DiskCode) (n : ℕ) (hn : d.nodes ≤ n) :
    d.leavesThrough n = d.nodes + 1 := by
  induction d generalizing n with
  | point => simp [DiskCode.leavesThrough, DiskCode.nodes]
  | bridge a b ia ib =>
    cases n with
    | zero => simp [DiskCode.nodes] at hn
    | succ n =>
      have ha : a.nodes ≤ n := by simp only [DiskCode.nodes] at hn; omega
      have hb : b.nodes ≤ n := by simp only [DiskCode.nodes] at hn; omega
      simp only [DiskCode.leavesThrough, ia n ha, ib n hb, DiskCode.nodes]
      omega
  | ring p side runs a b ia ib =>
    cases n with
    | zero => simp [DiskCode.nodes] at hn
    | succ n =>
      have ha : a.nodes ≤ n := by simp only [DiskCode.nodes] at hn; omega
      have hb : b.nodes ≤ n := by simp only [DiskCode.nodes] at hn; omega
      simp only [DiskCode.leavesThrough, ia n ha, ib n hb, DiskCode.nodes]
      omega

theorem leavesThrough_step (d : DiskCode) (hn : d ≠ .point) (n : ℕ) :
    d.leavesThrough (n + 1) = d.detached.leavesThrough n + d.retained.leavesThrough n := by
  cases d with
  | point => exact (hn rfl).elim
  | bridge a b =>
    simp only [DiskCode.leavesThrough, DiskCode.detached, DiskCode.retained]
    split_ifs <;> omega
  | ring p side runs a b => rfl

theorem wellFormed_zero_perimeter (d : DiskCode) (hd : d.WellFormed)
    (hp : d.perimeter = 0) : d = .point := by
  cases d with
  | point => rfl
  | bridge a b => simp [DiskCode.perimeter] at hp
  | ring p side runs a b =>
    have := hd.1
    simp only [DiskCode.perimeter] at hp
    omega

theorem partition_zero : partition 0 = 1 := by
  unfold partition
  rw [tsum_eq_single DiskCode.point]
  · simp [DiskCode.perimeter, diskWeight, DiskCode.WellFormed, DiskCode.volume]
  · intro d hd
    by_cases hw : d.WellFormed
    · have hp : d.perimeter ≠ 0 := fun hp => hd (wellFormed_zero_perimeter d hw hp)
      simp [hp]
    · simp [diskWeight, hw]

theorem diskMass_zero (d : DiskCode) :
    diskMass 0 d = if d = .point then 1 else 0 := by
  by_cases hd : d = .point
  · subst d
    simp [diskMass, partition_zero, DiskCode.perimeter, diskWeight,
      DiskCode.WellFormed, DiskCode.volume]
  · have hz : diskMass 0 d = 0 := by
      by_contra h
      obtain ⟨hw, hp⟩ := diskMass_ne_zero h
      exact hd (wellFormed_zero_perimeter d hw hp)
    simp [hd, hz]

theorem leavesThrough_zero_mean (n : ℕ) :
    (∑' d, diskMass 0 d * (d.leavesThrough n : ℝ≥0∞)) = 1 := by
  rw [tsum_eq_single DiskCode.point]
  · simp [diskMass_zero, DiskCode.leavesThrough]
  · intro d hd
    simp [diskMass_zero, hd]

/-- A superharmonic weight bounds every finite-depth marked-vertex sum. -/
theorem leavesThrough_mean_le (hf : ∀ p, partition p < ⊤)
    (W : ℕ → ℝ≥0∞) (hzero : 1 ≤ W 0)
    (hsuper : ∀ p, 0 < p → (∑' a, oneStepMass p a *
      (W a.child + W (a.next p))) ≤ W p) (n p : ℕ) :
    (∑' d, diskMass p d * (d.leavesThrough n : ℝ≥0∞)) ≤ W p := by
  induction n generalizing p with
  | zero =>
    by_cases hp : p = 0
    · subst p
      simpa only [leavesThrough_zero_mean] using hzero
    · have hz : (∑' d, diskMass p d * (d.leavesThrough 0 : ℝ≥0∞)) = 0 := by
        apply ENNReal.tsum_eq_zero.mpr
        intro d
        cases d with
        | point => simp [diskMass, DiskCode.perimeter, Ne.symm hp]
        | bridge a b => simp [DiskCode.leavesThrough]
        | ring s side runs a b => simp [DiskCode.leavesThrough]
      rw [hz]
      exact bot_le
  | succ n ih =>
    by_cases hp : p = 0
    · subst p
      simpa only [leavesThrough_zero_mean] using hzero
    · have hpos : 0 < p := Nat.pos_of_ne_zero hp
      calc
        _ = ∑' d, diskMass p d *
            ((d.detached.leavesThrough n : ℝ≥0∞) + d.retained.leavesThrough n) := by
          apply tsum_congr
          intro d
          by_cases hz : diskMass p d = 0
          · simp [hz]
          · have hd := diskMass_ne_zero hz
            have hn : d ≠ .point := by
              intro he
              rw [he, DiskCode.perimeter] at hd
              omega
            rw [leavesThrough_step d hn n, Nat.cast_add]
        _ = ∑' a, oneStepMass p a *
            ((∑' d, diskMass a.child d * (d.leavesThrough n : ℝ≥0∞)) +
              (∑' d, diskMass (a.next p) d * (d.leavesThrough n : ℝ≥0∞))) :=
          oneStep_additive_moment hf p hpos (fun d => (d.leavesThrough n : ℝ≥0∞))
        _ ≤ ∑' a, oneStepMass p a * (W a.child + W (a.next p)) := by
          apply ENNReal.tsum_le_tsum
          intro a
          exact mul_le_mul_of_nonneg_left (add_le_add (ih _) (ih _)) bot_le
        _ ≤ W p := hsuper p hpos

/-- The infinite marked sum is bounded using a common depth for each finite set. -/
theorem pointedMean_le_superharmonic (hf : ∀ p, partition p < ⊤)
    (W : ℕ → ℝ≥0∞) (hzero : 1 ≤ W 0)
    (hsuper : ∀ p, 0 < p → (∑' a, oneStepMass p a *
      (W a.child + W (a.next p))) ≤ W p) (p : ℕ) :
    pointedPartition p / partition p ≤ W p := by
  rw [← pointedMean_eq]
  rw [ENNReal.tsum_eq_iSup_sum]
  apply iSup_le
  intro s
  let n := s.sup DiskCode.nodes
  calc
    _ = ∑ d ∈ s, diskMass p d * (d.leavesThrough n : ℝ≥0∞) := by
      apply Finset.sum_congr rfl
      intro d hd
      rw [leavesThrough_full d n (Finset.le_sup hd)]
    _ ≤ ∑' d, diskMass p d * (d.leavesThrough n : ℝ≥0∞) :=
      ENNReal.sum_le_tsum _
    _ ≤ W p := leavesThrough_mean_le hf W hzero hsuper n p

end CriticalFK.F14
