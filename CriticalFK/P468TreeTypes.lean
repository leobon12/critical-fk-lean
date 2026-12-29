import CriticalFK.P468TreeJoint
import CriticalFK.S44StatementsNest

/-! The four boundary data and the alternating cuts of Q15. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal Classical
namespace CriticalFK.P468
open P25

def criticalPm : Pm :=
  ⟨2 * lm4, 2 * lm4, mul_pos (by norm_num) lm4_pos,
    mul_pos (by norm_num) lm4_pos, by linarith [lm4_pos]⟩

theorem critical_ht_zero : criticalPm.ht 0 = 0 := by
  unfold Pm.ht criticalPm
  rw [min_eq_left (by linarith [lm4_pos]), max_eq_right (by linarith [lm4_pos])]

theorem critical_ht_neg : criticalPm.ht (-lm4) = -lm4 := by
  unfold Pm.ht criticalPm
  rw [min_eq_left (by linarith [lm4_pos]), max_eq_right (by linarith)]

theorem critical_ht_pos : criticalPm.ht lm4 = lm4 := by
  unfold Pm.ht criticalPm
  rw [min_eq_left (by linarith), max_eq_right (by linarith [lm4_pos])]

def beadType : Side → Bool → Ty
  | .left, false => ⟨.A1, 0⟩
  | .left, true => ⟨.B1, -lm4⟩
  | .right, false => ⟨.B2, 0⟩
  | .right, true => ⟨.A2, lm4⟩

def beadValues (s : Side) (e : Bool) : ℝ × ℝ :=
  let o := if e then s.sign * (2 * lm4) else 0
  let t := s.sign * lm4
  (s.select o t, s.select t o)

theorem beadType_values (s : Side) (e : Bool) : criticalPm.yl (beadType s e) = beadValues s e := by
  cases s <;> cases e <;>
    simp [beadType, beadValues, Pm.yl, Pm.v1, Pm.v2, critical_ht_zero,
      critical_ht_neg, critical_ht_pos, Side.select, Side.sign] <;> ring

theorem beadType_valid (s : Side) (e : Bool) : criticalPm.Vt (beadType s e) := by
  have h := lm4_pos
  cases s <;> cases e <;> simp only [beadType, Pm.Vt, criticalPm, mem_Icc, mem_Ioo]
  all_goals constructor
  all_goals first | constructor <;> linarith | intro _; constructor <;> linarith

def beadOrientation (e : Bool) : ℝ := if e then 1 else -1

def beadSplit (s : Side) (e : Bool) : Spl :=
  std (beadValues s e) (s.sign * lm4) (beadOrientation e)

theorem beadSplit_fits (s : Side) (e : Bool) :
    Fits (beadValues s e) (s.sign * lm4) (beadOrientation e) := by
  have h := lm4_pos
  cases s <;> cases e <;> refine ⟨?_, ?_, ?_⟩ <;>
    simp [beadValues, beadOrientation, Side.select, Side.sign] <;> linarith [Real.pi_pos]

theorem beadSplit_ok (s : Side) (e : Bool) :
    (beadSplit s e).Ok (criticalPm.yl (beadType s e)) (2 * lm4) := by
  rw [beadType_values]
  apply std_ok (beadSplit_fits s e)
  · have h := (beadType_valid s e).abs
    rw [beadType_values] at h
    simpa only [criticalPm, max_self] using h
  · have h := lm4_pos
    cases s <;> cases e <;>
      simp only [beadOrientation, Side.sign, Bool.false_eq_true, ↓reduceIte,
        neg_one_mul, one_mul, sub_neg_eq_add, neg_add_cancel, add_neg_cancel, abs_zero,
        abs_le] <;> constructor <;> first | constructor <;> linarith | linarith

def oldType (s : Side) (e : Bool) : Ty :=
  ⟨.P, if e then s.sign * (2 * lm4) else 0⟩

theorem oldType_valid (s : Side) (e : Bool) : criticalPm.Vt (oldType s e) := by
  have h := lm4_pos
  cases s <;> cases e <;> simp [oldType, Pm.Vt, criticalPm, Side.sign] <;> linarith

theorem beadSplit_old (s : Side) (e : Bool) (k : ℕ) :
    (beadSplit s e).lr (s, k) = criticalPm.yl (oldType s e) := by
  cases s <;> cases e <;>
    simp [beadSplit, std, beadValues, beadOrientation, oldType, Pm.yl,
      Side.select, Side.sign] <;> ring

theorem beadSplit_next (s : Side) (e : Bool) (k : ℕ) :
    (beadSplit s e).lr (s.opp, k) = criticalPm.yl (beadType s (!e)) := by
  rw [beadType_values]
  cases s <;> cases e <;>
    simp [beadSplit, std, beadValues, beadOrientation, Side.select, Side.sign, Side.opp] <;> ring

theorem beadSplit_ni (s : Side) (e : Bool) :
    ∀ᵐ c ∂(beadSplit s e).law, NI H ((beadSplit s e).reg c) := std_ni (beadSplit_fits s e)

theorem beadValues_data (s : Side) (n : ℕ) :
    S44.beadData s n = S41.heights (beadValues s (decide (Even n))).1
      (beadValues s (decide (Even n))).2 := by
  simp only [S44.beadData, beadValues, decide_eq_true_eq]
  rfl

end CriticalFK.P468

#print axioms CriticalFK.P468.beadSplit_ok
#print axioms CriticalFK.P468.beadSplit_next
