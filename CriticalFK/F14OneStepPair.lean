import CriticalFK.F14OneStep

namespace CriticalFK.F14
open scoped ENNReal

theorem oneStep_pair_fiber (p : ℕ) (hp : 0 < p) (a : Step) (d e : DiskCode) :
    (∑' m : DiskCode, if (m.step, m.detached, m.retained) = (a, d, e)
      then diskMass p m else 0) =
      oneStepMass p a * (diskMass a.child d * diskMass (a.next p) e) := by
  classical
  have he : (∑' m : DiskCode, if (m.step, m.detached, m.retained) = (a, d, e)
      then diskMass p m else 0) = budgetJointMass p 1 [a] [d, e] := by
    rw [budgetJointMass_sum]
    apply tsum_congr
    intro m
    by_cases hz : diskMass p m = 0
    · simp [hz]
    · rw [(run_one p m (diskMass_ne_zero hz).2 hp).1,
        (run_one p m (diskMass_ne_zero hz).2 hp).2]
      simp only [Prod.mk.injEq, List.cons.injEq, and_true]
  rw [he, budget_fillings p 1 hp]
  simp only [oneStepMass, children, fillingProduct, mul_one]

/-- The complete one-step product law, allowing different tests of the two disks. -/
theorem oneStep_pair_expectation (p : ℕ) (hp : 0 < p)
    (F : Step → DiskCode → DiskCode → ℝ≥0∞) :
    (∑' a, ∑' d, ∑' e, oneStepMass p a *
      (diskMass a.child d * diskMass (a.next p) e) * F a d e) =
      ∑' m, diskMass p m * F m.step m.detached m.retained := by
  classical
  simp_rw [← oneStep_pair_fiber p hp]
  have h := tsum_pushforward (diskMass p)
    (fun m => (m.step, m.detached, m.retained)) (fun x => F x.1 x.2.1 x.2.2)
  calc
    _ = ∑' a, ∑' de : DiskCode × DiskCode,
        (∑' m, if (m.step, m.detached, m.retained) = (a, de.1, de.2)
          then diskMass p m else 0) * F a de.1 de.2 := by
      apply tsum_congr
      intro a
      exact (ENNReal.tsum_prod (f := fun d e =>
        (∑' m, if (m.step, m.detached, m.retained) = (a, d, e)
          then diskMass p m else 0) * F a d e)).symm
    _ = _ := (ENNReal.tsum_prod (f := fun a (de : DiskCode × DiskCode) =>
        (∑' m, if (m.step, m.detached, m.retained) = (a, de.1, de.2)
          then diskMass p m else 0) * F a de.1 de.2)).symm.trans h

theorem oneStep_two_moments (hf : ∀ p, partition p < ⊤)
    (p : ℕ) (hp : 0 < p) (u v : DiskCode → ℝ≥0∞) :
    (∑' d, diskMass p d * (u d.detached + v d.retained)) =
      ∑' a, oneStepMass p a *
        ((∑' d, diskMass a.child d * u d) +
          (∑' e, diskMass (a.next p) e * v e)) := by
  rw [← oneStep_pair_expectation p hp (fun _ d e => u d + v e)]
  apply tsum_congr
  intro a
  simp only [mul_add, ENNReal.tsum_add]
  have hu (d : DiskCode) :
      (∑' e, oneStepMass p a * (diskMass a.child d * diskMass (a.next p) e) * u d) =
        oneStepMass p a * diskMass a.child d * u d := by
    have he (e : DiskCode) :
        oneStepMass p a * (diskMass a.child d * diskMass (a.next p) e) * u d =
        (oneStepMass p a * diskMass a.child d * u d) * diskMass (a.next p) e := by
      ac_rfl
    simp_rw [he, ENNReal.tsum_mul_left, diskMass_sum _ (ne_of_lt (hf _)), mul_one]
  simp_rw [hu, mul_assoc, ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_mul_right, diskMass_sum _ (ne_of_lt (hf _)), one_mul]

theorem diskMass_perimeter_test (hf : ∀ p, partition p < ⊤)
    (p : ℕ) (W : ℕ → ℝ≥0∞) :
    (∑' d, diskMass p d * W d.perimeter) = W p := by
  calc
    _ = ∑' d, diskMass p d * W p := by
      apply tsum_congr
      intro d
      by_cases hz : diskMass p d = 0
      · simp [hz]
      · rw [(diskMass_ne_zero hz).2]
    _ = _ := by rw [ENNReal.tsum_mul_right, diskMass_sum p (ne_of_lt (hf p)), one_mul]

end CriticalFK.F14
