import CriticalFK.P70Vertices

noncomputable section
open scoped Classical
namespace CriticalFK.P70
open ST1 S03

theorem reachable_map {α β : Type*} (G : SimpleGraph α) (H : SimpleGraph β) (f : α → β)
    (hf : ∀ a b, G.Adj a b → H.Reachable (f a) (f b)) {a b : α}
    (h : G.Reachable a b) : H.Reachable (f a) (f b) := by
  rcases h with ⟨p⟩
  induction p with
  | nil => exact .rfl
  | cons h p ih => exact (hf _ _ h).trans ih

def tutteVertexGraph {n : ℕ+} (M : Decorated n) : SimpleGraph (TutteSide M) :=
  relationGraph (fun a b => tutteRotate M a = b)

theorem tutteVertex_step {n : ℕ+} (M : Decorated n) (a : TutteSide M) :
    (tutteVertexGraph M).Reachable a (tutteRotate M a) := by
  exact SimpleGraph.ConnectedComponent.eq.mp (component_perm_step (tutteRotate M) a).symm

theorem tutteVertex_reduced_step {n : ℕ+} (M : Decorated n) (t : Flag n) :
    (tutteVertexGraph M).Reachable (.inl t) (.inl (reducedRotate M t)) := by
  by_cases ht : firstFlag M t
  · have h := (tutteVertex_step M (.inl t)).trans (tutteVertex_step M (tutteRotate M (.inl t)))
    rwa [tutteRotate_first_twice M t ht] at h
  · have h := tutteVertex_step M (.inl t)
    rwa [tutteRotate_second M t ht] at h

theorem tutteVertex_blue_step {n : ℕ+} (M : Decorated n) (d : Dart n) :
    (tutteVertexGraph M).Reachable (.inl (d, false)) (.inl (M.1.val d, false)) := by
  have h := (tutteVertex_reduced_step M (M.1.val d, false)).symm
  simpa only [reducedRotate, Bool.false_eq_true, ↓reduceIte, Equiv.symm_apply_apply] using h

theorem tutteVertex_red_step {n : ℕ+} (M : Decorated n) (d : Dart n) :
    (tutteVertexGraph M).Reachable (.inl (edgeFlip n d, true))
      (.inl (edgeFlip n (faceRotation M.1.val d), true)) := by
  have h := (tutteVertex_reduced_step M (edgeFlip n (faceRotation M.1.val d), true)).symm
  simpa only [reducedRotate, ↓reduceIte, faceRotation, Equiv.Perm.coe_mul,
    Function.comp_apply, edgeFlip_apply, Bool.not_not, Prod.eta, Equiv.apply_symm_apply] using h

theorem tutteVertex_blue_path {n : ℕ+} (M : Decorated n) (d e : Dart n)
    (h : (vertexGraph M.1.val).Reachable d e) :
    (tutteVertexGraph M).Reachable (.inl (d, false)) (.inl (e, false)) := by
  apply reachable_map (vertexGraph M.1.val) (tutteVertexGraph M) (fun a => .inl (a, false)) _ h
  intro a b hab
  rcases hab.2 with hab | hab
  · subst b; exact tutteVertex_blue_step M a
  · subst a; exact (tutteVertex_blue_step M b).symm

theorem tutteVertex_red_path {n : ℕ+} (M : Decorated n) (d e : Dart n)
    (h : (vertexGraph (faceRotation M.1.val)).Reachable d e) :
    (tutteVertexGraph M).Reachable (.inl (edgeFlip n d, true)) (.inl (edgeFlip n e, true)) := by
  apply reachable_map (vertexGraph (faceRotation M.1.val)) (tutteVertexGraph M)
    (fun a => .inl (edgeFlip n a, true)) _ h
  intro a b hab
  rcases hab.2 with hab | hab
  · subst b; exact tutteVertex_red_step M a
  · subst a; exact (tutteVertex_red_step M b).symm

theorem tutteVertex_flags {n : ℕ+} (M : Decorated n) (t u : Flag n)
    (h : sideVertex M (.inl t) = sideVertex M (.inl u)) :
    (tutteVertexGraph M).Reachable (.inl t) (.inl u) := by
  rcases t with ⟨d, b⟩
  rcases u with ⟨e, c⟩
  cases b <;> cases c <;> simp only [sideVertex, Bool.false_eq_true, ↓reduceIte] at h
  · exact tutteVertex_blue_path M d e (SimpleGraph.ConnectedComponent.eq.mp (Sum.inl.inj h))
  · cases h
  · cases h
  · have h' := tutteVertex_red_path M (edgeFlip n d) (edgeFlip n e)
      (SimpleGraph.ConnectedComponent.eq.mp (Sum.inr.inj h))
    simpa only [edgeFlip_apply, Bool.not_not] using h'

def sideAnchor {n : ℕ+} (M : Decorated n) : TutteSide M → Flag n
  | .inl t => t
  | .inr q => across M.1.val 1 (seam M (triangleFlag M q))

theorem tutteVertex_anchor {n : ℕ+} (M : Decorated n) (a : TutteSide M) :
    (tutteVertexGraph M).Reachable a (.inl (sideAnchor M a)) := by
  cases a with
  | inl t => exact .rfl
  | inr q => simpa only [tutteRotate_base, sideAnchor] using tutteVertex_step M (.inr q)

theorem sideVertex_anchor {n : ℕ+} (M : Decorated n) (a : TutteSide M) :
    sideVertex M (.inl (sideAnchor M a)) = sideVertex M a := by
  cases a with
  | inl t => rfl
  | inr q => simpa only [tutteRotate_base, sideAnchor] using sideVertex_rotate_base M q

theorem tutteVertex_reachable_iff {n : ℕ+} (M : Decorated n) (a b : TutteSide M) :
    (tutteVertexGraph M).Reachable a b ↔ sideVertex M a = sideVertex M b := by
  constructor
  · apply reachable_invariant
    intro a b h
    rcases h.2 with h | h
    · rw [← h, sideVertex_rotate]
    · rw [← h, sideVertex_rotate]
  · intro h
    apply (tutteVertex_anchor M a).trans
    apply SimpleGraph.Reachable.trans _ (tutteVertex_anchor M b).symm
    apply tutteVertex_flags
    rwa [sideVertex_anchor, sideVertex_anchor]

theorem sideVertex_surjective {n : ℕ+} (M : Decorated n) : Function.Surjective (sideVertex M) := by
  intro v
  cases v with
  | inl v =>
    refine v.ind ?_
    intro d
    exact ⟨.inl (d, false), rfl⟩
  | inr v =>
    refine v.ind ?_
    intro d
    refine ⟨.inl (edgeFlip n d, true), ?_⟩
    simp [sideVertex, edgeFlip_apply]

def tutteVertexEquiv {n : ℕ+} (M : Decorated n) :
    (tutteVertexGraph M).ConnectedComponent ≃ Vertex M.1.val ⊕ Face M.1.val :=
  Equiv.ofBijective
    (Quot.lift (sideVertex M) (fun _ _ h => (tutteVertex_reachable_iff M _ _).mp h))
    ⟨by
      intro a b
      refine a.ind ?_
      intro x
      refine b.ind ?_
      intro y h
      exact SimpleGraph.ConnectedComponent.eq.mpr ((tutteVertex_reachable_iff M x y).mpr h), by
      intro v
      obtain ⟨a, ha⟩ := sideVertex_surjective M v
      exact ⟨(tutteVertexGraph M).connectedComponentMk a, ha⟩⟩

theorem tutte_vertex_count {n : ℕ+} (M : Decorated n) :
    Nat.card (tutteVertexGraph M).ConnectedComponent = (n : ℕ) + 2 := by
  rw [Nat.card_congr (tutteVertexEquiv M), Nat.card_sum, Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card]
  exact M.1.property.2

#print axioms tutte_vertex_count
end CriticalFK.P70
