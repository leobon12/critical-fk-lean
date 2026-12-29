import CriticalFK.F14BranchPotential

namespace CriticalFK.F14
open scoped ENNReal

theorem bridge_balanced_sum (p : ℕ) (hp : 0 < p) (f : ℕ → ℝ≥0∞) :
    (∑' side, ∑' j, if (Step.bridge side j).Valid p then
      f j + f (p - j - 2) else 0) =
      2 * ∑ j ∈ Finset.range (p - 1), f j := by
  cases p with
  | zero => omega
  | succ p =>
    cases p with
    | zero => simp [Step.Valid, show ∀ j : ℕ, ¬ j + 2 ≤ 1 by omega]
    | succ n =>
      rw [tsum_side, ← ENNReal.tsum_add]
      have hs : ∀ j ≥ n + 1,
          ¬ (Step.bridge Side.left j).Valid (n + 1 + 1) ∧
          ¬ (Step.bridge Side.right j).Valid (n + 1 + 1) := by
        intro j hj
        simp only [Step.Valid]
        constructor <;> intro h <;> omega
      rw [tsum_eq_sum (s := Finset.range (n + 1)) (fun j hj => by
        have hj' : n + 1 ≤ j := Nat.le_of_not_gt (by simpa using hj)
        simp [(hs j hj').1, (hs j hj').2])]
      have he : n + 1 + 1 - 1 = n + 1 := by omega
      rw [he, ← reflected_balanced_sum]
      apply Finset.sum_congr rfl
      intro j hj
      have hjn : j ≤ n := by simpa using (Finset.mem_range.mp hj)
      have hidx : n + 1 + 1 - j - 2 = n - j := by omega
      have hl : (Step.bridge Side.left j).Valid (n + 1 + 1) ↔ j ≤ n - j := by
        simp only [Step.Valid, hidx]
        constructor
        · exact fun h => h.2.1
        · intro h; exact ⟨by omega, h, fun _ => trivial⟩
      have hr : (Step.bridge Side.right j).Valid (n + 1 + 1) ↔ j < n - j := by
        simp only [Step.Valid, hidx]
        constructor
        · intro h
          have hne : j ≠ n - j := by intro he; have := h.2.2 he; cases this
          omega
        · intro h; exact ⟨by omega, by omega, by omega⟩
      simp only [hl, hr, hidx]

theorem branch_bridge_sum (p : ℕ) (hp : 0 < p) :
    (∑' side, ∑' j, branchCoefficient p (.bridge side j)) =
      2 * bridgeScale * ∑ j ∈ Finset.range (p - 1), normalizedPartition j := by
  have he (side : Side) (j : ℕ) : branchCoefficient p (.bridge side j) =
      bridgeScale * (if (Step.bridge side j).Valid p then
        normalizedPartition j + normalizedPartition (p - j - 2) else 0) := by
    simp only [branchCoefficient, Step.exposure, Step.child, Step.next, pow_zero, mul_one]
    split_ifs <;> simp
  simp_rw [he, ENNReal.tsum_mul_left]
  rw [bridge_balanced_sum p hp]
  ring

theorem branch_face_sum (p : ℕ) (hp : 0 < p) :
    (∑' side, ∑' runs, branchCoefficient p (.face side runs)) =
      2 * bridgeScale * ((∑' q, normalizedPartition q) +
        ∑' k, normalizedPartition (p + k - 1)) := by
  have he (side : Side) : (∑' runs, branchCoefficient p (.face side runs)) =
      bridgeScale * ((∑' q, normalizedPartition q) +
        ∑' k, normalizedPartition (p + k - 1)) := by
    rw [tsum_list_cons _ (by simp [branchCoefficient, Step.Valid])]
    have hcons (n : ℕ) (ns : List ℕ) :
        branchCoefficient p (.face side (n :: ns)) =
          bridgeScale * runWeight (n :: ns) *
            (normalizedPartition (n + ns.sum) +
              normalizedPartition (p + ns.length - 1)) := by
      have hv : (Step.face side (n :: ns)).Valid p := by
        simp only [Step.Valid, List.length_cons]
        omega
      rw [branchCoefficient, if_pos hv]
      simp only [Step.exposure, Step.child, Step.next, List.sum_cons, List.length_cons]
      have hidx : p + (ns.length + 1) - 2 = p + ns.length - 1 := by omega
      rw [hidx]
      rfl
    simp_rw [hcons, mul_add, ENNReal.tsum_add, mul_assoc, ENNReal.tsum_mul_left]
    rw [runWeight_sum_test]
    congr 1
    have hlength : (∑' n, ∑' ns, runWeight (n :: ns) *
        normalizedPartition (p + ns.length - 1)) =
        ∑' k, normalizedPartition (p + k - 1) := by
      simp_rw [runWeight_cons, mul_assoc, ENNReal.tsum_mul_left,
        ENNReal.tsum_mul_right, geometric_run_sum, one_mul]
      exact runWeight_length_test (fun k => normalizedPartition (p + k - 1))
    rw [hlength]
  simp_rw [he]
  rw [tsum_side]
  ring

end CriticalFK.F14
