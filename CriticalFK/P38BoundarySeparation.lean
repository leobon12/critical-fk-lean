import CriticalFK.P38S43LayerGeometry

/-! Separation of boundaries in a tree of open domains. Sibling separation
comes from U6.1a. Separation of different generations additionally requires
that each child closure stays inside its parent. -/

noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory IGBlueprint
open scoped Classical

namespace CriticalFK.P38

theorem disjoint_closures_of_frontiers {X : Type*} [TopologicalSpace X]
    {D E : Set X} (hD : IsOpen D) (hE : IsOpen E) (hDE : Disjoint D E)
    (hf : Disjoint (frontier D) (frontier E)) : Disjoint (closure D) (closure E) := by
  rw [closure_eq_self_union_frontier E, disjoint_union_right]
  refine ⟨hDE.closure_left hE, ?_⟩
  rw [closure_eq_self_union_frontier D, disjoint_union_left]
  exact ⟨(hDE.closure_right hD).mono_right frontier_subset_closure, hf⟩

structure SeparatedDomainTree (X : Type*) [TopologicalSpace X] where
  domain : List ℕ → Set X
  active : List ℕ → Prop
  isOpen : ∀ s, IsOpen (domain s)
  parent_active : ∀ i s, active (i :: s) → active s
  child_closure : ∀ i s, active (i :: s) → closure (domain (i :: s)) ⊆ domain s
  siblings : ∀ s i j, active (i :: s) → active (j :: s) → i ≠ j →
    Disjoint (closure (domain (i :: s))) (closure (domain (j :: s)))

namespace SeparatedDomainTree
variable {X : Type*} [TopologicalSpace X] (T : SeparatedDomainTree X)

theorem active_suffix (s t : List ℕ) (h : T.active (s ++ t)) : T.active t := by
  induction s with
  | nil => exact h
  | cons i s ih => exact ih (T.parent_active i (s ++ t) h)

theorem domain_suffix (s t : List ℕ) (h : T.active (s ++ t)) :
    T.domain (s ++ t) ⊆ T.domain t := by
  induction s with
  | nil => exact subset_rfl
  | cons i s ih =>
    exact (subset_closure.trans (T.child_closure i (s ++ t) h)).trans
      (ih (T.parent_active i (s ++ t) h))

theorem closure_proper_suffix {s : List ℕ} (hs : s ≠ []) (t : List ℕ)
    (h : T.active (s ++ t)) : closure (T.domain (s ++ t)) ⊆ T.domain t := by
  cases s with
  | nil => exact (hs rfl).elim
  | cons i s =>
    exact (T.child_closure i (s ++ t) h).trans
      (T.domain_suffix s t (T.parent_active i (s ++ t) h))

theorem root_disjoint {s : List ℕ} (hs : s ≠ []) (ha : T.active s) :
    Disjoint (frontier (T.domain [])) (frontier (T.domain s)) := by
  have hc : closure (T.domain s) ⊆ T.domain [] := by
    simpa only [List.append_nil] using T.closure_proper_suffix hs [] (by simpa using ha)
  exact (disjoint_frontier_iff_isOpen.2 (T.isOpen [])).mono_right
    (frontier_subset_closure.trans hc)

def shift (i : ℕ) : SeparatedDomainTree X where
  domain s := T.domain (s ++ [i])
  active s := T.active (s ++ [i])
  isOpen s := T.isOpen _
  parent_active j s := T.parent_active j (s ++ [i])
  child_closure j s := T.child_closure j (s ++ [i])
  siblings s j k := T.siblings (s ++ [i]) j k

theorem frontiers_disjoint (s t : List ℕ) (hs : T.active s) (ht : T.active t)
    (hne : s ≠ t) : Disjoint (frontier (T.domain s)) (frontier (T.domain t)) := by
  induction s using List.reverseRecOn generalizing T t with
  | nil => exact T.root_disjoint (Ne.symm hne) ht
  | append_singleton s i ih =>
    rcases List.eq_nil_or_concat' t with rfl | ⟨t, j, rfl⟩
    · exact (T.root_disjoint hne hs).symm
    · by_cases hij : i = j
      · subst j
        exact ih (T.shift i) t hs ht (fun h => hne (congrArg (· ++ [i]) h))
      · have hsi : T.active [i] := T.active_suffix s [i] hs
        have htj : T.active [j] := T.active_suffix t [j] ht
        exact (T.siblings [] i j hsi htj hij).mono
          (frontier_subset_closure.trans (closure_mono (T.domain_suffix s [i] hs)))
          (frontier_subset_closure.trans (closure_mono (T.domain_suffix t [j] ht)))

end SeparatedDomainTree

def ChildClosureInside (U : Window) (c : ℝ) (k : Fld U) : Prop :=
  ∀ s i, ActiveNode U c k (i :: s) →
    closure (onSphere (nodeState U c k (i :: s)).1) ⊆
      onSphere (nodeState U c k s).1

theorem cell_domains_disjoint (U : Window) (A : S10.Layer) {i j : ℕ} (hij : i ≠ j) :
    Disjoint (points (S10.cell U A i)) (points (S10.cell U A j)) := by
  apply disjoint_left.2
  intro z hi hj
  exact hij (P202.cell_unique hi hj)

theorem sphereWindow_isOpen (U : Window) : IsOpen (onSphere U) :=
  OnePoint.isOpenMap_coe _ U.isOpen

theorem node_siblings_disjoint (U : Window) (c : ℝ) (k : Fld U)
    (s : List ℕ) {i j : ℕ} (hij : i ≠ j) :
    Disjoint (onSphere (nodeState U c k (i :: s)).1)
      (onSphere (nodeState U c k (j :: s)).1) :=
  (cell_domains_disjoint (nodeState U c k s).1 (nodeLayer U c k s) hij).image
    OnePoint.coe_injective.injOn (subset_univ _) (subset_univ _)

theorem nesting_boundaries_disjoint {U : Window} {c : ℝ} {k : Fld U}
    (hc : ChildClosureInside U c k)
    (hs : ∀ s i j, ActiveNode U c k (i :: s) → ActiveNode U c k (j :: s) → i ≠ j →
      Disjoint (frontier (onSphere (nodeState U c k (i :: s)).1))
        (frontier (onSphere (nodeState U c k (j :: s)).1))) :
    Pairwise (fun s t : ActiveIndex U c k =>
      Disjoint (frontier (onSphere (nodeState U c k s).1))
        (frontier (onSphere (nodeState U c k t).1))) := by
  let T : SeparatedDomainTree ST3.Sphere := {
    domain := fun s => onSphere (nodeState U c k s).1
    active := ActiveNode U c k
    isOpen := fun s => sphereWindow_isOpen _
    parent_active := fun _ _ h => h.1
    child_closure := fun i s => hc s i
    siblings := fun s i j hi hj hij => disjoint_closures_of_frontiers
      (sphereWindow_isOpen _) (sphereWindow_isOpen _)
      (node_siblings_disjoint U c k s hij) (hs s i j hi hj hij) }
  intro s t hst
  exact T.frontiers_disjoint s t s.property.2 t.property.2
    (fun h => hst (Subtype.ext h))

#print axioms SeparatedDomainTree.frontiers_disjoint
#print axioms nesting_boundaries_disjoint

end CriticalFK.P38
