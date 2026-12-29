import CriticalFK.P73Incidences
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.Dynamics.PeriodicPts.Lemmas

noncomputable section
open scoped Classical
namespace CriticalFK.P73
open ST1 S03

def permGraph {α : Type} (σ : Equiv.Perm α) : SimpleGraph α :=
  relationGraph (fun a b => σ a = b)

theorem permGraph_step {α : Type} (σ : Equiv.Perm α) (a : α) :
    (permGraph σ).Reachable a (σ a) := by
  by_cases h : a = σ a
  · rw [← h]
  · exact SimpleGraph.Adj.reachable ⟨h, Or.inl rfl⟩

theorem permGraph_iterate {α : Type} (σ : Equiv.Perm α) (a : α) (n : ℕ) :
    (permGraph σ).Reachable a (σ^[n] a) := by
  induction n with
  | zero => exact .rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (permGraph_step σ _)

theorem permGraph_reachable_iff {α : Type} [Finite α] (σ : Equiv.Perm α) (a b : α) :
    (permGraph σ).Reachable a b ↔ σ.SameCycle a b := by
  constructor
  · rintro ⟨w⟩
    induction w with
    | nil => exact .rfl
    | cons h w ih =>
      apply Equiv.Perm.SameCycle.trans _ ih
      rcases h.2 with h | h
      · rw [← h]
        exact Equiv.Perm.SameCycle.apply_right .rfl
      · rw [← h]
        exact Equiv.Perm.SameCycle.apply_left .rfl
  · intro h
    obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
    simpa only [Equiv.Perm.coe_pow] using permGraph_iterate σ a n

def permOrbitEquiv {α : Type} [Finite α] (σ : Equiv.Perm α) (a : α) :
    Fin (Function.minimalPeriod σ a) ≃ {b : α // σ.SameCycle a b} :=
  Equiv.ofBijective (fun i => ⟨σ^[i.val] a,
    (permGraph_reachable_iff σ _ _).mp (permGraph_iterate σ a i.val)⟩) ⟨by
      intro i j h
      apply Fin.ext
      exact Function.iterate_injOn_Iio_minimalPeriod i.isLt j.isLt (congrArg Subtype.val h), by
      intro b
      obtain ⟨n, hn⟩ := b.property.exists_nat_pow_eq
      have hm : 0 < Function.minimalPeriod σ a :=
        Function.minimalPeriod_pos_of_mem_periodicPts (σ.injective.mem_periodicPts a)
      refine ⟨⟨n % Function.minimalPeriod σ a, Nat.mod_lt _ hm⟩, ?_⟩
      apply Subtype.ext
      change σ^[n % Function.minimalPeriod σ a] a = b.val
      rw [Function.iterate_mod_minimalPeriod_eq]
      simpa only [Equiv.Perm.coe_pow] using hn⟩

theorem face_eq_iff_sameCycle {e : ℕ+} (M : PlanarMap e) (a b : Dart e) :
    faceOf M a = faceOf M b ↔ (faceRotation M.val).SameCycle a b := by
  exact SimpleGraph.ConnectedComponent.eq.trans
    (permGraph_reachable_iff (faceRotation M.val) a b)

def faceOrbitEquiv {e : ℕ+} (M : PlanarMap e) (a : Dart e) :
    Fin (Function.minimalPeriod (faceRotation M.val) a) ≃
      {b : Dart e // b ∈ faceDarts M (faceOf M a)} :=
  (permOrbitEquiv (faceRotation M.val) a).trans
    (Equiv.subtypeEquivRight (fun b => by
      simp only [faceDarts, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [eq_comm, face_eq_iff_sameCycle]))

theorem faceDegree_eq_period {e : ℕ+} (M : PlanarMap e) (a : Dart e) :
    faceDegree M (faceOf M a) = Function.minimalPeriod (faceRotation M.val) a := by
  simpa [faceDegree] using (Fintype.card_congr (faceOrbitEquiv M a)).symm

theorem face_iterate_degree {e : ℕ+} (M : PlanarMap e) (a : Dart e) :
    (faceRotation M.val)^[faceDegree M (faceOf M a)] a = a := by
  rw [faceDegree_eq_period]
  exact Function.iterate_minimalPeriod

theorem boundary_period {e : ℕ+} {p : ℕ} {T : Decorated e} (h : IsDisk p T) :
    Function.minimalPeriod (faceRotation T.1.val) (root e) = p := by
  rw [← faceDegree_eq_period]
  exact h.2.1

/-- Boundary occurrences form one cyclic list even at repeated vertices or edges. -/
def boundaryEquiv {e : ℕ+} {p : ℕ} {T : Decorated e} (h : IsDisk p T) :
    Fin p ≃ {a : Dart e // a ∈ faceDarts T.1 (faceOf T.1 (root e))} :=
  (finCongr (boundary_period h).symm).trans (faceOrbitEquiv T.1 (root e))

theorem boundaryEquiv_apply {e : ℕ+} {p : ℕ} {T : Decorated e} (h : IsDisk p T)
    (i : Fin p) : (boundaryEquiv h i).val = (faceRotation T.1.val)^[i.val] (root e) := rfl

#print axioms boundaryEquiv
#print axioms face_iterate_degree
end CriticalFK.P73
