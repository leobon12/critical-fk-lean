import CriticalFK.P1022Plan

noncomputable section
set_option autoImplicit false
open Set MeasureTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1093
open S10 P38 P1022

def WalkEncoding : Prop :=
  S43.U6_1a → ∀ a : ℝ, 0 < a → ∀ R : ℕ, a < (R : ℝ) + 1 → ∀ c : ℝ,
    ∃ w : ℕ → Fld (P203.fieldBall R) → ℤ,
      (∀ j, Measurable (w j)) ∧
      (∀ᵐ h ∂gffLaw (P203.fieldBall R) (fun _ => c),
        ∀ j, w (j + 1) h = w j h + 1 ∨ w (j + 1) h = w j h - 1) ∧
      ∀ᵐ h ∂gffLaw (P203.fieldBall R) (fun _ => c),
        RegularStopped a (P203.fieldBall R) c h ∧ ∀ j,
          (stoppedState a (P203.fieldBall R) c h j).2 = c + (w j h : ℝ) * (2 * heightGap)

def StoppedCylinders : Prop :=
  S43.U6_1a → ∀ a : ℝ, 0 < a → ∀ R : ℕ, a < (R : ℝ) + 1 → ∀ c : ℝ,
    ∀ n : ℕ, ∀ s : Fin n → Bool,
      (gffLaw (P203.fieldBall R) (fun _ => c)) {h | ∀ i : Fin n,
        (stoppedState a (P203.fieldBall R) c h (i + 1)).2 =
          (stoppedState a (P203.fieldBall R) c h i).2 +
            (if s i then 1 else -1) * (2 * heightGap)} = (1 / 2 : ℝ≥0∞) ^ n

theorem Gap2_plan (he : WalkEncoding) (hp : StoppedCylinders) : P1022.Gap2 := by
  intro hF a ha R hR c
  obtain ⟨w, hm, hs, hr⟩ := he hF a ha R hR c
  refine ⟨w, ⟨hm, hs, ?_⟩, hr⟩
  intro n s
  rw [← hp hF a ha R hR c n s]
  apply measure_congr
  filter_upwards [hr] with h hh
  apply propext
  apply forall_congr'
  intro i
  rw [hh.2, hh.2]
  have hg : 2 * heightGap ≠ 0 := mul_ne_zero (by norm_num) heightGap_pos.ne'
  have hc : ((if s i then 1 else -1 : ℤ) : ℝ) =
      (if s i then 1 else -1 : ℝ) := by split <;> norm_num
  rw [← hc, add_assoc, ← add_mul, add_right_inj, mul_left_inj' hg, ← Int.cast_add,
    Int.cast_inj]

#print axioms Gap2_plan
end CriticalFK.P1093
