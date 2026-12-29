import CriticalFK.P70PermutationSurgery
import Mathlib.GroupTheory.Perm.Cycle.Basic

noncomputable section
open scoped Classical
namespace CriticalFK.P70
open ST1 S03

theorem reachable_sameCycle {α : Type} (p : Equiv.Perm α) {a b : α}
    (h : (permGraph p).Reachable a b) : p.SameCycle a b := by
  rcases h with ⟨w⟩
  induction w with
  | nil => exact .rfl
  | cons h w ih =>
    apply Equiv.Perm.SameCycle.trans _ ih
    rcases h.2 with h | h
    · subst_vars; exact ⟨1, by simp⟩
    · subst_vars; exact (show p.SameCycle _ (p _) from ⟨1, by simp⟩).symm

def cycleSet {α : Type} [Fintype α] (p : Equiv.Perm α) (c : (permGraph p).ConnectedComponent) : Finset α :=
  Finset.univ.filter (fun a => (permGraph p).connectedComponentMk a = c)

theorem cycleSet_apply {α : Type} [Fintype α] (p : Equiv.Perm α)
    (c : (permGraph p).ConnectedComponent) (a : α) : p a ∈ cycleSet p c ↔ a ∈ cycleSet p c := by
  simp only [cycleSet, Finset.mem_filter, Finset.mem_univ, true_and]
  have h : (permGraph p).connectedComponentMk (p a) = (permGraph p).connectedComponentMk a :=
    component_perm_step p a
  rw [h]

theorem cycleSet_isCycleOn {α : Type} [Fintype α] (p : Equiv.Perm α)
    (c : (permGraph p).ConnectedComponent) : p.IsCycleOn (cycleSet p c) := by
  refine ⟨⟨fun a ha => (cycleSet_apply p c a).mpr ha, p.injective.injOn, ?_⟩, ?_⟩
  · intro a ha
    refine ⟨p.symm a, ?_, p.apply_symm_apply a⟩
    apply (cycleSet_apply p c _).mp
    rw [Equiv.apply_symm_apply]
    exact ha
  · intro a ha b hb
    apply reachable_sameCycle p
    apply SimpleGraph.ConnectedComponent.eq.mp
    exact (Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm

theorem cycleSet_nonempty {α : Type} [Fintype α] (p : Equiv.Perm α)
    (c : (permGraph p).ConnectedComponent) : (cycleSet p c).Nonempty := by
  refine c.ind ?_
  intro a
  exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩

def cycleLabel {α : Type} [Fintype α] (p : Equiv.Perm α)
    (c : (permGraph p).ConnectedComponent) : Fin (cycleSet p c).card ≃ {a // a ∈ cycleSet p c} :=
  let a := (cycleSet_nonempty p c).choose
  let ha := (cycleSet_nonempty p c).choose_spec
  let h := cycleSet_isCycleOn p c
  Equiv.ofBijective (fun i => ⟨(p ^ i.val) a, by
    have hm := h.1.mapsTo
    exact hm.iterate i.val ha⟩) ⟨by
      intro i j hij
      have hh := (h.pow_apply_eq_pow_apply ha).mp (congrArg Subtype.val hij)
      change i.val % (cycleSet p c).card = j.val % (cycleSet p c).card at hh
      apply Fin.ext
      exact (Nat.mod_eq_of_lt i.isLt).symm.trans (hh.trans (Nat.mod_eq_of_lt j.isLt)), by
      intro b
      obtain ⟨i, hi, he⟩ := h.exists_pow_eq ha b.property
      exact ⟨⟨i, hi⟩, Subtype.ext he⟩⟩

theorem cycleLabel_succ {α : Type} [Fintype α] (p : Equiv.Perm α)
    (c : (permGraph p).ConnectedComponent) (i : Fin (cycleSet p c).card) :
    (cycleLabel p c ⟨(i.val + 1) % (cycleSet p c).card,
      Nat.mod_lt _ (Finset.card_pos.mpr (cycleSet_nonempty p c))⟩).val =
      p (cycleLabel p c i).val := by
  change (p ^ ((i.val + 1) % (cycleSet p c).card)) (cycleSet_nonempty p c).choose =
    p ((p ^ i.val) (cycleSet_nonempty p c).choose)
  rw [← Equiv.Perm.mul_apply, ← pow_succ']
  exact (cycleSet_isCycleOn p c).pow_apply_eq_pow_apply (cycleSet_nonempty p c).choose_spec |>.mpr
    (Nat.mod_modEq _ _)

#print axioms cycleLabel_succ
end CriticalFK.P70
