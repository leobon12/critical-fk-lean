import CriticalFK.P38ConformalTree

/-! A conformal chart transports every active vertex, with no loss or
duplication. The resulting equivalence transports the boundary of its cell. -/

noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory IGBlueprint
open SupercriticalConformalCovariance SupercriticalConformalCovariance.ZBConformal
open scoped Classical

namespace CriticalFK.P38
open S10

theorem conformal_tree_child_bijOn {U V : Window} {f : ℂ → ℂ}
    (hf : IsConformalBijection f U V) {c : ℝ} {k : Fld V}
    (hk : ∀ t, ActiveNode V c k t →
      ConformalCompatible hf (nodeState V c k t).1 (nodeState V c k t).2
        (restrictField (nodeState V c k t).1 k))
    (s : List ℕ) (hs : ActiveNode U c (distPullback hf k) s) :
    let t := treeReindex (conformalTreeIndex V c k f) s
    BijOn (conformalTreeIndex V c k f t)
      {i | CellIndex (nodeState U c (distPullback hf k) s).1
        (nodeLayer U c (distPullback hf k) s) i}
      {i | CellIndex (nodeState V c k t).1 (nodeLayer V c k t) i} := by
  let t := treeReindex (conformalTreeIndex V c k f) s
  obtain ⟨ht, he⟩ := conformal_tree_states hf hk s hs
  have hL := conformal_nodeLayer hf he (hk t ht)
  have hset : {i | CellIndex (nodeState U c (distPullback hf k) s).1
      (nodeLayer U c (distPullback hf k) s) i} =
      {i | CellIndex (conformalPullWindow hf (nodeState V c k t).1)
        (conformalPullLayer (conformalPullWindow hf (nodeState V c k t).1)
          (nodeState V c k t).1 f (nodeLayer V c k t)) i} := by
    ext i
    rw [he]
    exact cellIndex_of_trace_eq _ hL.1 i
  dsimp only
  rw [hset]
  exact conformalIndex_bijOn
    (conformalPullWindow_bijection hf (node_domain_subset_root V c k t)) _

theorem conformal_tree_bijOn {U V : Window} {f : ℂ → ℂ}
    (hf : IsConformalBijection f U V) {c : ℝ} {k : Fld V}
    (hk : ∀ t, ActiveNode V c k t →
      ConformalCompatible hf (nodeState V c k t).1 (nodeState V c k t).2
        (restrictField (nodeState V c k t).1 k)) :
    BijOn (treeReindex (conformalTreeIndex V c k f))
      {s | s ≠ [] ∧ ActiveNode U c (distPullback hf k) s}
      {s | s ≠ [] ∧ ActiveNode V c k s} :=
  treeReindex_bijOn_nonroot trivial trivial (fun _ _ => Iff.rfl)
    (fun _ _ => Iff.rfl) (conformal_tree_child_bijOn hf hk)

def conformalTreeEquiv {U V : Window} {f : ℂ → ℂ}
    (hf : IsConformalBijection f U V) {c : ℝ} {k : Fld V}
    (hk : ∀ t, ActiveNode V c k t →
      ConformalCompatible hf (nodeState V c k t).1 (nodeState V c k t).2
        (restrictField (nodeState V c k t).1 k)) :
    ActiveIndex U c (distPullback hf k) ≃ ActiveIndex V c k :=
  Set.BijOn.equiv _ (conformal_tree_bijOn hf hk)

theorem conformalTreeEquiv_state {U V : Window} {f : ℂ → ℂ}
    (hf : IsConformalBijection f U V) {c : ℝ} {k : Fld V}
    (hk : ∀ t, ActiveNode V c k t →
      ConformalCompatible hf (nodeState V c k t).1 (nodeState V c k t).2
        (restrictField (nodeState V c k t).1 k))
    (s : ActiveIndex U c (distPullback hf k)) :
    nodeState U c (distPullback hf k) s =
      (conformalPullWindow hf (nodeState V c k (conformalTreeEquiv hf hk s)).1,
        (nodeState V c k (conformalTreeEquiv hf hk s)).2) :=
  (conformal_tree_states hf hk s s.property.2).2

theorem conformalTreeEquiv_boundary {U V : Window}
    (f : ST3.Sphere ≃ₜ ST3.Sphere)
    (hf : IsUniformization f (onSphere U) (onSphere V)) {c : ℝ} {k : Fld V}
    (hk : ∀ t, ActiveNode V c k t →
      ConformalCompatible (conformal_localCoord hf)
        (nodeState V c k t).1 (nodeState V c k t).2
        (restrictField (nodeState V c k t).1 k))
    (s : ActiveIndex U c (distPullback (conformal_localCoord hf) k)) :
    f '' frontier (onSphere (nodeState U c (distPullback (conformal_localCoord hf) k) s).1) =
      frontier (onSphere (nodeState V c k (conformalTreeEquiv (conformal_localCoord hf) hk s)).1) := by
  rw [conformalTreeEquiv_state (conformal_localCoord hf) hk s]
  dsimp only
  rw [f.image_frontier, conformalPullWindow_sphere f hf (node_domain_subset_root _ _ _ _),
    f.surjective.image_preimage]

#print axioms conformal_tree_bijOn
#print axioms conformalTreeEquiv_boundary

end CriticalFK.P38
