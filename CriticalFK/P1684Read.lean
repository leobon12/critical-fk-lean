import CriticalFK.P1684List

/-! P1684: what a port reads. The reading of a side is oriented (`ori`): number 0 runs with the boundary, number 1 against it. A consumed
slot has a place in the state of its piece (`Cons`). -/
noncomputable section
open Set
open scoped Classical BigOperators
namespace CriticalFK.P1684
open I01 S03 P872 P873 P875 P1514 P1683
open P865 hiding reqs

variable {c : FiniteChartCode} {x : PalmSample} {P : ℝ} {m : MosaicMarks} {n : S12.Address} {l : ℕ}

section state
variable {z : PeelState (ST1.representative x.2.1.1.1)} {v b : ℕ}

theorem read_left {A : List ℕ} (hA : A <+: z.frame.active :: (z.frame.left.reverse ++ [z.frame.target])) (hb : A[b]? = some v) :
    ∃ U, Slot z v U ∧ Near c x P m 0 (ori 0 A b v) U := by
  obtain ⟨R, hR⟩ := hA
  have hl := (List.getElem?_eq_some_iff.1 hb).1
  have e : cyc z = z.frame.right ++ (A ++ R) := by rw [cyc, hR]
  refine ⟨_, ⟨z.frame.right.length + b, ?_, rfl⟩, near_of ?_ fun w _ => ?_⟩
  · rw [e, List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left, List.getElem?_append_left hl, hb]
  · simp [ori, crd, crn]
  · change total (A.take b) w = total ((cyc z).take _) w - total ((cyc z).take _) w
    rw [e, take_append_ge (Nat.le_add_right _ _), take_append_le le_rfl, List.take_length, Nat.add_sub_cancel_left, take_append_le hl.le]
    ring

theorem read_right (ha : ∀ w ∈ P1630.even c x P m, w z.frame.active = 0) (hb : (z.frame.active :: z.frame.right.reverse)[b]? = some v) :
    ∃ U, Slot z v U ∧ Near c x P m 0 (ori 1 (z.frame.active :: z.frame.right.reverse) b v) U := by
  have hl := (List.getElem?_eq_some_iff.1 hb).1
  simp only [List.length_cons, List.length_reverse] at hl
  have e : cyc z = (z.frame.right ++ [z.frame.active]) ++ (z.frame.left.reverse ++ [z.frame.target]) := by simp [cyc]
  have e' : z.frame.active :: z.frame.right.reverse = (z.frame.right ++ [z.frame.active]).reverse := by simp
  have hv : (z.frame.right ++ [z.frame.active])[z.frame.right.length - b]? = some v := by
    rw [e', List.getElem?_reverse (by simp; omega)] at hb
    rw [← hb]; congr 1; simp
  refine ⟨_, ⟨z.frame.right.length - b, ?_, rfl⟩, near_of ?_ fun w hw => ?_⟩
  · rw [e, List.getElem?_append_left (by simp), hv]
  · simp only [ori, crd, crn, one_ne_zero, ite_false, Prod.fst_sub]; omega
  · change -(total ((z.frame.active :: z.frame.right.reverse).take b) w + w v) = total ((cyc z).take _) w - total ((cyc z).take _) w
    have f1 : total ((cyc z).take (z.frame.right.length - b)) w = total (z.frame.right.take (z.frame.right.length - b)) w := by
      rw [cyc, take_append_le (Nat.sub_le _ _)]
    have f2 : total ((cyc z).take z.frame.right.length) w = total z.frame.right w := by rw [cyc, take_append_le le_rfl, List.take_length]
    have f3 : total ((z.frame.active :: z.frame.right.reverse).take (b + 1)) w = total z.frame.right w - total (z.frame.right.take (z.frame.right.length - b)) w := by
      have hle : b + 1 ≤ (z.frame.right ++ [z.frame.active]).length := by rw [List.length_append]; exact Nat.succ_le_succ (by omega)
      rw [e', take_reverse_total hle, total_append,
        show (z.frame.right ++ [z.frame.active]).length - (b + 1) = z.frame.right.length - b by simp, take_append_le (Nat.sub_le _ _)]
      simp [total_cons, total_nil, ha w hw]
    rw [← take_succ_total hb, f1, f2, f3]; ring

theorem sideLabels_eq (b : S08.SlotFrame) (s : F14.Side) : sideLabels b s = (b.active :: (b.sideList s).reverse).zipIdx := rfl

/-- A side list read by a port. -/
def sideOf (k : ℕ) (b : S08.SlotFrame) : List ℕ := if k = 0 then b.active :: b.left.reverse else b.active :: b.right.reverse

theorem read_side (ha : ∀ w ∈ P1630.even c x P m, w z.frame.active = 0) {k : ℕ} (hb : (sideOf k z.frame)[b]? = some v) :
    ∃ U, Slot z v U ∧ Near c x P m 0 (ori k (sideOf k z.frame) b v) U := by
  by_cases hk : k = 0
  · subst hk
    exact read_left ⟨[z.frame.target], by simp [sideOf]⟩ hb
  · have e : sideOf k z.frame = z.frame.active :: z.frame.right.reverse := by simp [sideOf, hk]
    rw [e] at hb ⊢
    have h1 : ori k (z.frame.active :: z.frame.right.reverse) b v = ori 1 (z.frame.active :: z.frame.right.reverse) b v := by simp [ori, hk]
    rw [h1]
    exact read_right ha hb
end state
end CriticalFK.P1684
