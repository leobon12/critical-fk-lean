import CriticalFK.P161PeelWord
import CriticalFK.P419Raw
import CriticalFK.S21DefsSchedule

noncomputable section
open scoped BigOperators ENNReal Classical
namespace CriticalFK.P400
open F14 S19

def move (a : Step) : Fin 2 × ℤ :=
  (if a.side = .left then 0 else 1, a.increment)

lemma face_projection (side : Side) (F : ℤ → ℝ≥0∞) :
    (∑' r : List ℕ, rawAtom (.face side r) * F ((r.length : ℤ) - 2)) =
      ∑' k : ℕ, (1 / 8 * P161.runMass (k + 1)) * F ((k : ℤ) - 1) := by
  have hterm (k : ℕ) : (1 / 8 * P161.runMass (k + 1)) * F ((k : ℤ) - 1) =
      ∑' r : List ℕ, if r.length = k + 1 then
        rawAtom (.face side r) * F ((r.length : ℤ) - 2) else 0 := by
    unfold P161.runMass P161.lenSum
    rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_right]
    refine tsum_congr fun r => ?_
    by_cases hr : r.length = k + 1
    · simp only [hr, ite_true, rawAtom, S08.markedWeight, Nat.succ_pos, ite_true,
        P161.cStar_inv_sq]
      simp only [mul_assoc (1 / 8 : ℝ), ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 8),
        P161.eighth_ofReal]
      congr 2
      omega
    · simp [hr]
  simp_rw [hterm]
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun r => ?_
  by_cases hr : r.length = 0
  · simp [hr, rawAtom, S08.markedWeight]
  · rw [tsum_eq_single (r.length - 1)]
    · rw [ite_eq_left (by omega)]
    · intro k hk
      exact if_neg (by omega)

lemma marked_projection (F : (Fin 2 × ℤ) → ℝ≥0∞) :
    (∑' a : Step, rawAtom a * F (move a)) =
      ∑' a : Fin 2 × ℤ, P419.stepWeight a * F a := by
  have side (s : Side) (b : Fin 2) (hb : b = if s = .left then 0 else 1) :
      (∑' j : ℕ, rawAtom (.bridge s j) * F (b, -(j : ℤ) - 2)) +
      (∑' r : List ℕ, rawAtom (.face s r) * F (b, (r.length : ℤ) - 2)) =
      ∑' z : ℤ, P419.stepWeight (b, z) * F (b, z) := by
    rw [face_projection s (fun z => F (b, z)), P161.tsum_int]
    congr 1
    · refine tsum_congr fun j => ?_
      congr 1
      change ENNReal.ofReal (S03.cStar⁻¹ ^ 2 * S03.f j) = (1 / 2) * F10.rawWeight _
      rw [P419.RawWeightCompatibility_of, ← mul_assoc, one_div,
        ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul, P161.side_bridge]
    · refine tsum_congr fun k => ?_
      congr 1
      change _ = (1 / 2 : ℝ≥0∞) * F10.rawWeight _
      rw [P419.RawWeightCompatibility_of, ← mul_assoc,
        show (1 / 2 : ℝ≥0∞) * 2 = 1 by simpa only [one_div] using
          (ENNReal.inv_mul_cancel (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num)), one_mul,
        P161.side_face_E P73.E3_3_of]
  rw [P161.tsum_step, ENNReal.tsum_prod', ENNReal.tsum_prod', ENNReal.tsum_prod']
  simp only [move, Step.side, Step.increment]
  rw [P161.tsum_side, P161.tsum_side]
  conv_rhs => rw [tsum_fintype, Fin.sum_univ_two]
  simp only [ite_true, show Side.right ≠ Side.left by decide, ite_false]
  rw [← side .left 0 rfl, ← side .right 1 rfl]
  ac_rfl

end CriticalFK.P400
