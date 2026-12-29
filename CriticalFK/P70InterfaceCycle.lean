import CriticalFK.P70CycleLabels
import CriticalFK.P70Perimeters

noncomputable section
open scoped Classical
namespace CriticalFK.P70
open ST1 S03

def interfaceNext {n : ℕ+} (M : Decorated n) (t : ST1.Flag n) : ST1.Flag n :=
  if t.2 then seam M t else across M.1.val 1 t

def interfacePrev {n : ℕ+} (M : Decorated n) (t : ST1.Flag n) : ST1.Flag n :=
  if t.2 then across M.1.val 1 t else seam M t

theorem interfaceNext_bit {n : ℕ+} (M : Decorated n) (t : ST1.Flag n) :
    (interfaceNext M t).2 = !t.2 := by
  unfold interfaceNext
  split
  · exact seam_bit M t
  · exact across_bit M.1.val 1 t

theorem interfacePrev_bit {n : ℕ+} (M : Decorated n) (t : ST1.Flag n) :
    (interfacePrev M t).2 = !t.2 := by
  unfold interfacePrev
  split
  · exact across_bit M.1.val 1 t
  · exact seam_bit M t

def interfacePerm {n : ℕ+} (M : Decorated n) : Equiv.Perm (ST1.Flag n) where
  toFun := interfaceNext M
  invFun := interfacePrev M
  left_inv t := by
    unfold interfacePrev
    rw [interfaceNext_bit]
    cases hb : t.2 <;> simp only [hb, Bool.not_false, Bool.not_true, Bool.false_eq_true,
      eq_self, ite_true, ite_false, interfaceNext]
    · exact across_involutive M.1.val 1 t
    · exact seam_involutive M t
  right_inv t := by
    unfold interfaceNext
    rw [interfacePrev_bit]
    cases hb : t.2 <;> simp only [hb, Bool.not_false, Bool.not_true, Bool.false_eq_true,
      eq_self, ite_true, ite_false, interfacePrev]
    · exact seam_involutive M t
    · exact across_involutive M.1.val 1 t

theorem interfacePerm_graph {n : ℕ+} (M : Decorated n) :
    permGraph (interfacePerm M) = interfaceGraph M.1.val M.2 := by
  ext t u
  change (t ≠ u ∧ (interfaceNext M t = u ∨ interfaceNext M u = t)) ↔
    (t ≠ u ∧ ((across M.1.val 1 t = u ∨ seam M t = u) ∨
      (across M.1.val 1 u = t ∨ seam M u = t)))
  have hl : across M.1.val 1 t = u ↔ across M.1.val 1 u = t :=
    ⟨fun h => by rw [← h]; exact across_involutive _ _ _,
     fun h => by rw [← h]; exact across_involutive _ _ _⟩
  have hs : seam M t = u ↔ seam M u = t :=
    ⟨fun h => by rw [← h]; exact seam_involutive _ _,
     fun h => by rw [← h]; exact seam_involutive _ _⟩
  have hbl : across M.1.val 1 t = u → u.2 = !t.2 := fun h =>
    h.symm ▸ across_bit M.1.val 1 t
  have hbs : seam M t = u → u.2 = !t.2 := fun h => h.symm ▸ seam_bit M t
  cases ht : t.2 <;> cases hu : u.2 <;>
    simp only [interfaceNext, ht, hu, Bool.false_eq_true, eq_self, ite_true, ite_false]
  all_goals simp only [ht, hu, Bool.not_false, Bool.not_true, Bool.false_eq_true, Bool.true_eq_false] at hbl hbs
  all_goals tauto

#print axioms interfacePerm_graph
end CriticalFK.P70
