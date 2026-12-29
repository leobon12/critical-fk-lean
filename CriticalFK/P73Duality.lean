import CriticalFK.P73RibbonEuler

noncomputable section
open scoped Classical
namespace CriticalFK.P73
open ST1 Equiv SimpleGraph

variable {α : Type} [Finite α]

def cycleConjEquiv (f g : Perm α) : CycleClass (g * f * g⁻¹) ≃ CycleClass f :=
  Equiv.ofBijective
    (Quot.lift (fun a => cycleClass f (g⁻¹ a)) (fun a b h =>
      (cycleClass_eq_iff f _ _).mpr (Perm.sameCycle_conj.mp
        ((permGraph_reachable_iff _ _ _).mp h)))) ⟨by
      intro c d
      refine c.ind ?_
      intro a
      refine d.ind ?_
      intro b h
      apply ConnectedComponent.eq.mpr
      apply (permGraph_reachable_iff _ _ _).mpr
      exact Perm.sameCycle_conj.mpr ((cycleClass_eq_iff f _ _).mp h), by
      intro c
      refine c.ind ?_
      intro a
      refine ⟨cycleClass (g * f * g⁻¹) (g a), ?_⟩
      change cycleClass f (g⁻¹ (g a)) = cycleClass f a
      simp⟩

theorem cycleCount_conj (f g : Perm α) : cycleCount (g * f * g⁻¹) = cycleCount f :=
  Nat.card_congr (cycleConjEquiv f g)

theorem cycleCount_inv (f : Perm α) : cycleCount f⁻¹ = cycleCount f := by
  apply Nat.card_congr
  exact componentEquiv _ _ (fun a b => by
    rw [permGraph_reachable_iff, permGraph_reachable_iff, Perm.sameCycle_inv])

variable {n : ℕ+}

theorem flip_inv : (edgeFlip n)⁻¹ = edgeFlip n := by
  apply Equiv.ext
  intro d
  apply (edgeFlip n).injective
  simp only [Perm.inv_def, Equiv.apply_symm_apply, edgeFlip_involutive']

theorem partialFlip_inv (A : Finset (Edge n)) : (partialFlip A)⁻¹ = partialFlip A := by
  apply Equiv.ext
  intro d
  apply (partialFlip A).injective
  rw [Perm.inv_def, Equiv.apply_symm_apply]
  change d = (if (partialFlip A d).1 ∈ A then edgeFlip n (partialFlip A d) else partialFlip A d)
  by_cases hd : d.1 ∈ A <;> simp [partialFlip_apply, hd, P70.edgeFlip_apply]

theorem partialFlip_compl (A : Finset (Edge n)) : partialFlip Aᶜ = edgeFlip n * partialFlip A := by
  apply Equiv.ext
  intro d
  by_cases hd : d.1 ∈ A <;> simp [partialFlip_apply, hd, Perm.mul_apply, edgeFlip_involutive']

theorem cycleCount_rotation (σ : Rotation n) : cycleCount σ = vertexCount σ := by
  simpa only [boundaryPerm, partialFlip_empty, one_mul] using cycleCount_boundary_empty σ

theorem doubleDual_rotation' (σ : Rotation n) :
    faceRotation (faceRotation σ) = edgeFlip n * σ * (edgeFlip n)⁻¹ := by
  change (σ⁻¹ * edgeFlip n)⁻¹ * edgeFlip n = _
  rw [mul_inv_rev, inv_inv, flip_inv]

theorem dual_connected (σ : Rotation n)
    (h : ∀ a b, (clusterGraph σ Finset.univ).Reachable a b) :
    ∀ a b, (clusterGraph (faceRotation σ) Finset.univ).Reachable a b := by
  intro a b
  apply graph_transfer (clusterGraph σ Finset.univ) _ _ (h a b)
  have hr : ∀ a, (clusterGraph (faceRotation σ) Finset.univ).Reachable a (σ a) := by
    intro a
    have h₁ := (cluster_rotate (faceRotation σ) Finset.univ ((faceRotation σ).symm a)).symm
    simp only [Equiv.apply_symm_apply] at h₁
    have h₂ := cluster_flip (faceRotation σ) Finset.univ ((faceRotation σ).symm a)
      (Finset.mem_univ _)
    have he : edgeFlip n ((faceRotation σ).symm a) = σ a := by
      change edgeFlip n ((σ⁻¹ * edgeFlip n)⁻¹ a) = σ a
      rw [mul_inv_rev, inv_inv, Perm.mul_apply, flip_inv, edgeFlip_involutive']
    exact he ▸ h₁.trans h₂
  intro x y hxy
  rcases hxy.2 with (hxy | ⟨_, hxy⟩) | (hxy | ⟨_, hxy⟩)
  · subst y; exact hr x
  · subst y; exact cluster_flip _ _ _ (Finset.mem_univ _)
  · subst x; exact (hr y).symm
  · subst x; exact (cluster_flip _ _ _ (Finset.mem_univ _)).symm

theorem dual_planar' (M : PlanarMap n) : Planar (faceRotation M.val) := by
  refine ⟨dual_connected M.val M.property.1, ?_⟩
  have he : vertexCount (faceRotation (faceRotation M.val)) = vertexCount M.val := by
    rw [← cycleCount_rotation, doubleDual_rotation', cycleCount_conj, cycleCount_rotation]
  rw [he, Nat.add_comm]
  exact M.property.2

def planarDual (M : PlanarMap n) : PlanarMap n := ⟨faceRotation M.val, dual_planar' M⟩

theorem complementary_boundary_count (σ : Rotation n) (A : Finset (Edge n)) :
    cycleCount (boundaryPerm (faceRotation σ) Aᶜ) = cycleCount (boundaryPerm σ A) := by
  have he : boundaryPerm (faceRotation σ) Aᶜ =
      (edgeFlip n * σ) * (boundaryPerm σ A)⁻¹ * (edgeFlip n * σ)⁻¹ := by
    change partialFlip Aᶜ * (σ⁻¹ * edgeFlip n) =
      (edgeFlip n * σ) * (partialFlip A * σ)⁻¹ * (edgeFlip n * σ)⁻¹
    rw [partialFlip_compl]
    simp only [mul_inv_rev, partialFlip_inv, flip_inv]
    group
  rw [he, cycleCount_conj, cycleCount_inv]

theorem planar_complement_components (M : PlanarMap n) (A : Finset (Edge n)) :
    k M.val A + A.card + 1 = k (faceRotation M.val) Aᶜ + vertexCount M.val := by
  have hp := ribbonEuler M A
  have hd := ribbonEuler (planarDual M) Aᶜ
  change cycleCount (boundaryPerm (faceRotation M.val) Aᶜ) + vertexCount (faceRotation M.val) =
    2 * k (faceRotation M.val) Aᶜ + Aᶜ.card at hd
  rw [complementary_boundary_count] at hd
  have he := M.property.2
  have ha := Finset.card_add_card_compl A
  simp only [Fintype.card_fin] at ha
  omega

theorem ell_ribbon_boundary (M : PlanarMap n) (A : Finset (Edge n)) :
    ell M.val A = cycleCount (boundaryPerm M.val A) := by
  have he := planar_complement_components M A
  have hr := ribbonEuler M A
  unfold ell dualEdges
  omega

theorem planar_ell_euler (M : PlanarMap n) (A : Finset (Edge n)) :
    ell M.val A + vertexCount M.val = 2 * k M.val A + A.card := by
  rw [ell_ribbon_boundary]
  exact ribbonEuler M A

#print axioms dual_planar'
#print axioms planar_complement_components
#print axioms planar_ell_euler
end CriticalFK.P73
