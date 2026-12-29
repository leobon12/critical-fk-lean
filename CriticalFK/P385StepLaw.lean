import CriticalFK.P73Proofs
import CriticalFK.F14TutteBridge
import CriticalFK.F14OneStep
import CriticalFK.P385Children

/-! Identification and normalization of the actual marked one-step weights. -/
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology Classical
namespace CriticalFK.P385
open F14

lemma actual_f_eq (p : ℕ) : S03.f p = criticalF p := by
  rw [P75.f_eq_diskCoeff_toReal P73.E3_3_of,
    ← P75.criticalMoment_eq_diskCoeff_toReal, criticalF_eq_spectral]

lemma actual_criticalC : S03.cStar = criticalC := by
  change Real.sqrt 8 = 1 / (2 * (1 / Real.sqrt 32))
  have h8 : 0 ≤ Real.sqrt 8 := Real.sqrt_nonneg _
  have h32 : 0 < Real.sqrt 32 := Real.sqrt_pos.2 (by norm_num)
  have he : Real.sqrt 32 = 2 * Real.sqrt 8 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 8),
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 32)]
  rw [one_div, one_div, mul_inv_rev, inv_inv]
  rw [he]
  ring

lemma actual_markedWeight_eq (a : Step) : S08.markedWeight a = markedRawWeight a := by
  cases a <;> simp only [S08.markedWeight, markedRawWeight, actual_f_eq, actual_criticalC]

lemma stepAtom_eq_oneStepMass {p : ℕ} (hp : 0 < p) (a : Step) :
    S19.stepAtom p a = oneStepMass p a := by
  rw [S19.stepAtom, oneStepMass_likelihood p hp]
  by_cases ha : a.Valid p
  · rw [if_pos ⟨hp, ha⟩, if_pos ha, S19.rawAtom, actual_markedWeight_eq, actual_f_eq, actual_f_eq,
      ENNReal.ofReal_mul (markedRawWeight_nonneg a)]
  · simp [ha]

lemma stepAtom_sum {p : ℕ} (hp : 0 < p) : (∑' a : Step, S19.stepAtom p a) = 1 := by
  simp only [stepAtom_eq_oneStepMass hp]
  exact oneStepMass_sum p hp (partition_finite p).ne

lemma stepAtom_real_hasSum {p : ℕ} (hp : 0 < p) :
    HasSum (fun a : Step => (S19.stepAtom p a).toReal) 1 := by
  have h := ENNReal.hasSum_toReal (show (∑' a : Step, S19.stepAtom p a) ≠ ⊤ by
    rw [stepAtom_sum hp]; norm_num)
  rw [← ENNReal.tsum_toReal_eq (fun a => stepAtom_ne_top p a), stepAtom_sum hp,
    ENNReal.toReal_one] at h
  exact h

lemma stoppedAtom_sum (p t s : ℕ) : (∑' w : Word, S19.stoppedAtom p t s w) = 1 := by
  induction t generalizing s with
  | zero => simp [S19.stoppedAtom]
  | succ t ih =>
    by_cases hs : s = 0 ∨ ¬ InBand p s
    · simp [S19.stoppedAtom, hs]
    rw [tsum_list_cons _ (by simp [S19.stoppedAtom, hs])]
    simp only [S19.stoppedAtom, if_neg hs]
    have hp : 0 < s := Nat.pos_of_ne_zero (fun h => hs (Or.inl h))
    simp only [zero_add, ENNReal.tsum_mul_left, ih, mul_one]
    exact stepAtom_sum hp

lemma stoppedAtom_real_hasSum (p t s : ℕ) :
    HasSum (fun w : Word => (S19.stoppedAtom p t s w).toReal) 1 := by
  have h := ENNReal.hasSum_toReal (show (∑' w : Word, S19.stoppedAtom p t s w) ≠ ⊤ by
    rw [stoppedAtom_sum]; norm_num)
  rw [← ENNReal.tsum_toReal_eq (fun w => stoppedAtom_ne_top p t s w), stoppedAtom_sum,
    ENNReal.toReal_one] at h
  exact h

lemma wordMass_sum (p : ℕ) : (∑' w : Word, S19.wordMass p w) = 1 :=
  stoppedAtom_sum p (segmentBudget p) p

lemma wordMass_real_hasSum (p : ℕ) : HasSum (fun w : Word => (S19.wordMass p w).toReal) 1 :=
  stoppedAtom_real_hasSum p (segmentBudget p) p

end CriticalFK.P385
