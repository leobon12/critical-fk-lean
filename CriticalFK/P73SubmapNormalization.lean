import CriticalFK.P73SubmapEuler

noncomputable section
open scoped Classical
namespace CriticalFK.P73
open ST1 Equiv SimpleGraph

def permutationGraphIso {α β : Type} (f : Perm α) (g : Perm β) (e : α ≃ β)
    (h : Function.Semiconj e f g) : permGraph f ≃g permGraph g where
  toEquiv := e
  map_rel_iff' := by
    intro a b
    change (e a ≠ e b ∧ (g (e a) = e b ∨ g (e b) = e a)) ↔
      (a ≠ b ∧ (f a = b ∨ f b = a))
    rw [← h a, ← h b]
    simp only [e.injective.eq_iff, ne_eq]

theorem cycleCount_equiv {α β : Type} [Finite α] [Finite β]
    (f : Perm α) (g : Perm β) (e : α ≃ β) (h : Function.Semiconj e f g) :
    cycleCount f = cycleCount g := Nat.card_congr (permutationGraphIso f g e h).connectedComponentEquiv

variable {n : ℕ+}

def submapSize (A : Finset (Edge n)) (r : retainedDarts A) : ℕ+ :=
  ⟨A.card, Finset.card_pos.mpr ⟨r.val.1, r.property⟩⟩

def submapEdgeEnum (A : Finset (Edge n)) (r : retainedDarts A) :
    Edge (submapSize A r) ≃ A :=
  let e : Edge (submapSize A r) ≃ A := Fintype.equivOfCardEq
    ((Fintype.card_fin A.card).trans (Fintype.card_coe A).symm)
  e.trans (Equiv.swap (e (root (submapSize A r)).1) ⟨r.val.1, r.property⟩)

theorem submapEdgeEnum_root (A : Finset (Edge n)) (r : retainedDarts A) :
    submapEdgeEnum A r (root (submapSize A r)).1 = ⟨r.val.1, r.property⟩ := by
  simp [submapEdgeEnum]

def retainedProductEquiv (A : Finset (Edge n)) : A × Bool ≃ retainedDarts A where
  toFun a := ⟨(a.1.val, a.2), a.1.property⟩
  invFun a := (⟨a.val.1, a.property⟩, a.val.2)
  left_inv _ := rfl
  right_inv _ := rfl

def submapDartEquiv (A : Finset (Edge n)) (r : retainedDarts A) :
    Dart (submapSize A r) ≃ retainedDarts A :=
  (Equiv.prodCongr (submapEdgeEnum A r) (Equiv.swap false r.val.2)).trans (retainedProductEquiv A)

theorem submapDartEquiv_root (A : Finset (Edge n)) (r : retainedDarts A) :
    submapDartEquiv A r (root (submapSize A r)) = r := by
  apply Subtype.ext
  change ((submapEdgeEnum A r (root (submapSize A r)).1).val,
    (Equiv.swap false r.val.2) false) = r.val
  rw [submapEdgeEnum_root, Equiv.swap_apply_left]

theorem submapDartEquiv_flip (A : Finset (Edge n)) (r : retainedDarts A)
    (a : Dart (submapSize A r)) :
    submapDartEquiv A r (edgeFlip (submapSize A r) a) = submapFlip A (submapDartEquiv A r a) := by
  apply Subtype.ext
  rcases a with ⟨i, b⟩
  have hbool : (Equiv.swap false r.val.2) (!b) = !((Equiv.swap false r.val.2) b) := by
    cases r.val.2 <;> cases b <;> decide
  simp only [submapDartEquiv, Equiv.trans_apply, Equiv.prodCongr_apply,
    retainedProductEquiv, Equiv.coe_fn_mk, submapFlip_apply, P70.edgeFlip_apply]
  exact Prod.ext rfl hbool

def normalizedRotation (σ : Rotation n) (A : Finset (Edge n)) (r : retainedDarts A) :
    Rotation (submapSize A r) :=
  (submapDartEquiv A r).trans ((submapRotation σ A).trans (submapDartEquiv A r).symm)

theorem normalizedRotation_congr (σ : Rotation n) (A : Finset (Edge n)) (r : retainedDarts A) :
    Function.Semiconj (submapDartEquiv A r) (normalizedRotation σ A r) (submapRotation σ A) := by
  intro a
  simp [normalizedRotation]

theorem normalizedFace_congr (σ : Rotation n) (A : Finset (Edge n)) (r : retainedDarts A) :
    Function.Semiconj (submapDartEquiv A r) (faceRotation (normalizedRotation σ A r))
      (submapBoundary σ A) := by
  intro a
  have hi := (normalizedRotation_congr σ A r).inverses_right
    (normalizedRotation σ A r).right_inv (submapRotation σ A).left_inv
  change submapDartEquiv A r ((normalizedRotation σ A r).symm
    (edgeFlip (submapSize A r) a)) = (submapRotation σ A).symm
      (submapFlip A (submapDartEquiv A r a))
  exact (hi _).trans (congrArg (submapRotation σ A).symm (submapDartEquiv_flip A r a))

theorem normalized_connected (σ : Rotation n) (A : Finset (Edge n)) (r : retainedDarts A)
    (hc : ∀ a b, (submapGraph σ A).Reachable a b) :
    ∀ a b, (clusterGraph (normalizedRotation σ A r) Finset.univ).Reachable a b := by
  intro a b
  have hh := hc (submapDartEquiv A r a) (submapDartEquiv A r b)
  have hn : ∀ x, (submapDartEquiv A r).symm (submapRotation σ A x) =
      normalizedRotation σ A r ((submapDartEquiv A r).symm x) := by
    intro x
    apply (submapDartEquiv A r).injective
    rw [apply_symm_apply, normalizedRotation_congr σ A r, apply_symm_apply]
  have he : ∀ x, (submapDartEquiv A r).symm (submapFlip A x) =
      edgeFlip (submapSize A r) ((submapDartEquiv A r).symm x) := by
    intro x
    apply (submapDartEquiv A r).injective
    rw [apply_symm_apply, submapDartEquiv_flip, apply_symm_apply]
  have ht := graph_reachable_map_on (submapGraph σ A)
    (clusterGraph (normalizedRotation σ A r) Finset.univ) (submapDartEquiv A r).symm
    (fun _ => True) (fun _ _ _ _ => trivial) (fun x y hxy _ => by
      rcases hxy.2 with (hxy | hxy) | (hxy | hxy)
      · subst y
        rw [hn]
        exact cluster_rotate _ _ _
      · subst y
        rw [he]
        exact cluster_flip _ _ _ (Finset.mem_univ _)
      · subst x
        rw [hn]
        exact (cluster_rotate _ _ _).symm
      · subst x
        rw [he]
        exact (cluster_flip _ _ _ (Finset.mem_univ _)).symm) hh trivial
  simpa only [symm_apply_apply] using ht

theorem normalized_planar (M : PlanarMap n) (A : Finset (Edge n)) (r : retainedDarts A)
    (hc : ∀ a b, (submapGraph M.val A).Reachable a b) : Planar (normalizedRotation M.val A r) := by
  refine ⟨normalized_connected M.val A r hc, ?_⟩
  have hv := cycleCount_equiv (normalizedRotation M.val A r) (submapRotation M.val A)
    (submapDartEquiv A r) (normalizedRotation_congr M.val A r)
  have hf := cycleCount_equiv (faceRotation (normalizedRotation M.val A r))
    (submapBoundary M.val A) (submapDartEquiv A r) (normalizedFace_congr M.val A r)
  rw [cycleCount_rotation] at hv hf
  rw [hv, hf]
  exact submap_euler M A r hc

def normalizedMap (M : PlanarMap n) (A : Finset (Edge n)) (r : retainedDarts A)
    (hc : ∀ a b, (submapGraph M.val A).Reachable a b) : PlanarMap (submapSize A r) :=
  ⟨normalizedRotation M.val A r, normalized_planar M A r hc⟩

#print axioms normalized_planar
end CriticalFK.P73
