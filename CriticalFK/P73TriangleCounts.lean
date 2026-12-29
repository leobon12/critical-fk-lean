import CriticalFK.P73SplitPeriods

noncomputable section
open scoped Classical
namespace CriticalFK.P73
open Equiv Function

variable {α : Type} [Finite α]

theorem tri_of_counts (f : Perm α) (P : α → Prop) (x : α)
    (hsize : cycleSize f x = 3) (hcross : crossedCycleSize f P x = 2) :
    P84.Tri f P x := by
  have hp : minimalPeriod f x = 3 := (cycleSize_eq_period f x).symm.trans hsize
  have h3 : f (f (f x)) = x := by
    have h := iterate_minimalPeriod (f := (f : α → α)) (x := x)
    rw [hp] at h
    exact h
  have hne : f x ≠ x := by
    intro h
    have h1 := minimalPeriod_eq_one_iff_isFixedPt.mpr (show IsFixedPt f x from h)
    omega
  let e : Fin 3 ≃ {y : α // f.SameCycle x y} :=
    (finCongr hp.symm).trans (permOrbitEquiv f x)
  let eP : {i : Fin 3 // P (e i).val} ≃ {y : α // f.SameCycle x y ∧ P y} :=
    (Equiv.subtypeEquiv e (fun _ => Iff.rfl)).trans
      (Equiv.subtypeSubtypeEquivSubtypeInter _ _)
  have hc : Nat.card {i : Fin 3 // P (f^[i.val] x)} = 2 :=
    (Nat.card_congr eP).trans hcross
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter,
    Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_zero] at hc
  simp only [Fin.val_zero, Fin.val_succ, Nat.zero_add, iterate_zero_apply,
    iterate_succ_apply', add_zero] at hc
  exact ⟨h3, hne, (P84.two_of _ _ _).mp hc⟩

#print axioms tri_of_counts
end CriticalFK.P73
