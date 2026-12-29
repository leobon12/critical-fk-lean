import CriticalFK.P70RawPermutations

noncomputable section
open scoped Classical
namespace CriticalFK.P70
open ST1 S03

theorem rawVertex_blue_path {n : ℕ+} (σ : Rotation n) (A : Finset (Edge n)) (d e : Dart n)
    (h : (vertexGraph σ).Reachable d e) :
    (rawVertexGraph σ A).Reachable (.inl (d, false)) (.inl (e, false)) := by
  apply reachable_map (vertexGraph σ) (rawVertexGraph σ A) (fun a => .inl (a, false)) _ h
  intro a b hab
  rcases hab.2 with hab | hab
  · subst b
    simpa only [Equiv.symm_apply_apply] using (rawVertex_blue_step σ A (σ a)).symm
  · subst a
    simpa only [Equiv.symm_apply_apply] using rawVertex_blue_step σ A (σ b)

theorem rawVertex_red_path {n : ℕ+} (σ : Rotation n) (A : Finset (Edge n)) (d e : Dart n)
    (h : (vertexGraph (faceRotation σ)).Reachable d e) :
    (rawVertexGraph σ A).Reachable (.inl (edgeFlip n d, true)) (.inl (edgeFlip n e, true)) := by
  have hs : ∀ d, (rawVertexGraph σ A).Reachable (.inl (edgeFlip n d, true))
      (.inl (edgeFlip n (faceRotation σ d), true)) := by
    intro d
    have h := (rawVertex_red_step σ A (edgeFlip n (faceRotation σ d))).symm
    simpa only [faceRotation, Equiv.Perm.coe_mul, Function.comp_apply, edgeFlip_apply,
      Bool.not_not, Prod.eta, Equiv.apply_symm_apply] using h
  apply reachable_map (vertexGraph (faceRotation σ)) (rawVertexGraph σ A)
    (fun a => .inl (edgeFlip n a, true)) _ h
  intro a b hab
  rcases hab.2 with hab | hab
  · subst b; exact hs a
  · subst a; exact (hs b).symm

theorem rawVertex_flags {n : ℕ+} (σ : Rotation n) (A : Finset (Edge n)) (t u : Flag n)
    (h : rawVertex σ A (.inl t) = rawVertex σ A (.inl u)) :
    (rawVertexGraph σ A).Reachable (.inl t) (.inl u) := by
  rcases t with ⟨d, b⟩
  rcases u with ⟨e, c⟩
  cases b <;> cases c <;> simp only [rawVertex, Bool.false_eq_true, ↓reduceIte] at h
  · exact rawVertex_blue_path σ A d e (SimpleGraph.ConnectedComponent.eq.mp (Sum.inl.inj h))
  · cases h
  · cases h
  · have h' := rawVertex_red_path σ A (edgeFlip n d) (edgeFlip n e)
      (SimpleGraph.ConnectedComponent.eq.mp (Sum.inr.inj h))
    simpa only [edgeFlip_apply, Bool.not_not] using h'

def rawAnchor {n : ℕ+} (σ : Rotation n) (A : Finset (Edge n)) : RawSide n → Flag n
  | .inl t => t
  | .inr d => if d.1 ∈ A then (σ.symm (edgeFlip n d), false) else (σ d, true)

theorem rawRotate_anchor {n : ℕ+} (σ : Rotation n) (A : Finset (Edge n)) (d : Dart n) :
    rawRotate σ A (.inr d) = .inl (rawAnchor σ A (.inr d)) := by
  rw [rawRotate_base]
  by_cases hd : d.1 ∈ A <;> simp [rawAnchor, hd]

theorem rawVertex_anchor {n : ℕ+} (σ : Rotation n) (A : Finset (Edge n)) (a : RawSide n) :
    (rawVertexGraph σ A).Reachable a (.inl (rawAnchor σ A a)) := by
  cases a with
  | inl t => exact .rfl
  | inr d => simpa only [rawRotate_anchor] using rawVertex_step σ A (.inr d)

theorem rawVertex_anchor_eq {n : ℕ+} (σ : Rotation n) (A : Finset (Edge n)) (a : RawSide n) :
    rawVertex σ A (.inl (rawAnchor σ A a)) = rawVertex σ A a := by
  cases a with
  | inl t => rfl
  | inr d => simpa only [rawRotate_anchor] using rawVertex_rotate σ A (.inr d)

theorem rawVertex_reachable_iff {n : ℕ+} (σ : Rotation n) (A : Finset (Edge n)) (a b : RawSide n) :
    (rawVertexGraph σ A).Reachable a b ↔ rawVertex σ A a = rawVertex σ A b := by
  constructor
  · apply reachable_invariant
    intro a b h
    rcases h.2 with h | h
    · rw [← h, rawVertex_rotate]
    · rw [← h, rawVertex_rotate]
  · intro h
    apply (rawVertex_anchor σ A a).trans
    apply SimpleGraph.Reachable.trans _ (rawVertex_anchor σ A b).symm
    apply rawVertex_flags
    rwa [rawVertex_anchor_eq, rawVertex_anchor_eq]

def rawVertexEquiv {n : ℕ+} (σ : Rotation n) (A : Finset (Edge n)) :
    (rawVertexGraph σ A).ConnectedComponent ≃ Vertex σ ⊕ Face σ :=
  Equiv.ofBijective
    (Quot.lift (rawVertex σ A) (fun _ _ h => (rawVertex_reachable_iff σ A _ _).mp h))
    ⟨by
      intro a b
      refine a.ind ?_
      intro x
      refine b.ind ?_
      intro y h
      exact SimpleGraph.ConnectedComponent.eq.mpr ((rawVertex_reachable_iff σ A x y).mpr h), by
      intro v
      cases v with
      | inl v =>
        refine v.ind ?_
        intro d
        exact ⟨(rawVertexGraph σ A).connectedComponentMk (.inl (d, false)), rfl⟩
      | inr v =>
        refine v.ind ?_
        intro d
        refine ⟨(rawVertexGraph σ A).connectedComponentMk (.inl (edgeFlip n d, true)), ?_⟩
        change rawVertex σ A (.inl (edgeFlip n d, true)) = _
        simp [rawVertex, edgeFlip_apply]⟩

def rawForget {n : ℕ+} : RawSide n → Dart n
  | .inl t => t.1
  | .inr d => d

theorem cluster_vertex_step {n : ℕ+} (σ : Rotation n) (d : Dart n) :
    (clusterGraph σ Finset.univ).Reachable d (σ d) := by
  by_cases hd : d = σ d
  · rw [← hd]
  · exact SimpleGraph.Adj.reachable ⟨hd, Or.inl (Or.inl rfl)⟩

theorem cluster_flip_step {n : ℕ+} (σ : Rotation n) (d : Dart n) :
    (clusterGraph σ Finset.univ).Reachable d (edgeFlip n d) := by
  by_cases hd : d = edgeFlip n d
  · rw [← hd]
  · exact SimpleGraph.Adj.reachable ⟨hd, Or.inl (Or.inr ⟨Finset.mem_univ _, rfl⟩)⟩

theorem cluster_vertex_step_symm {n : ℕ+} (σ : Rotation n) (d : Dart n) :
    (clusterGraph σ Finset.univ).Reachable d (σ.symm d) := by
  simpa only [Equiv.apply_symm_apply] using (cluster_vertex_step σ (σ.symm d)).symm

theorem rawForget_flip {n : ℕ+} (σ : Rotation n) (a : RawSide n) :
    (clusterGraph σ Finset.univ).Reachable (rawForget a) (rawForget (rawFlip σ a)) := by
  cases a with
  | inr d => exact cluster_flip_step σ d
  | inl t =>
    rcases t with ⟨d, b⟩
    cases b
    · exact cluster_vertex_step σ d
    · exact cluster_vertex_step_symm σ d

theorem rawForget_rotate {n : ℕ+} (σ : Rotation n) (A : Finset (Edge n)) (a : RawSide n) :
    (clusterGraph σ Finset.univ).Reachable (rawForget a) (rawForget (rawRotate σ A a)) := by
  cases a with
  | inl t =>
    rcases t with ⟨d, b⟩
    cases b
    · rw [rawRotate_blue]
      by_cases hd : d.1 ∈ A
      · simpa only [hd, ↓reduceIte, rawForget] using cluster_flip_step σ d
      · simpa only [hd, ↓reduceIte, rawForget] using cluster_vertex_step_symm σ d
    · rw [rawRotate_red]
      by_cases hd : d.1 ∈ A
      · simpa only [hd, ↓reduceIte, rawForget] using
          (cluster_flip_step σ d).trans (cluster_vertex_step σ (edgeFlip n d))
      · simpa only [hd, ↓reduceIte, rawForget] using cluster_flip_step σ d
  | inr d =>
    rw [rawRotate_base]
    by_cases hd : d.1 ∈ A
    · simpa only [hd, ↓reduceIte, rawForget] using
        (cluster_flip_step σ d).trans (cluster_vertex_step_symm σ (edgeFlip n d))
    · simpa only [hd, ↓reduceIte, rawForget] using cluster_vertex_step σ d

#print axioms rawVertexEquiv
end CriticalFK.P70
