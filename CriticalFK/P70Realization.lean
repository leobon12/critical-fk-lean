import CriticalFK.P70Connectivity
import CriticalFK.P70Transport

noncomputable section
open scoped Classical
namespace CriticalFK.P70
open ST1 S03

def tutteMapIso {n : ℕ+} (M : Decorated n) :
    clusterGraph (tutteRotation M) Finset.univ ≃g tutteMapGraph M where
  toEquiv := tutteDartLabel M
  map_rel_iff' := by
    intro a b
    change (tutteDartLabel M a ≠ tutteDartLabel M b ∧
      ((tutteRotate M (tutteDartLabel M a) = tutteDartLabel M b ∨
        tutteFlip M (tutteDartLabel M a) = tutteDartLabel M b) ∨
       (tutteRotate M (tutteDartLabel M b) = tutteDartLabel M a ∨
        tutteFlip M (tutteDartLabel M b) = tutteDartLabel M a))) ↔ _
    rw [← tutteDartLabel_rotation, ← tutteDartLabel_rotation,
      ← tutteDartLabel_flip, ← tutteDartLabel_flip]
    simp only [ne_eq, (tutteDartLabel M).injective.eq_iff, clusterGraph, relationGraph,
      Finset.mem_univ, true_and]

theorem tutteRotation_planar {n : ℕ+} (M : Decorated n) : Planar (tutteRotation M) := by
  constructor
  · intro a b
    exact (SimpleGraph.Iso.reachable_iff (φ := tutteMapIso M)).mp (tutteMap_connected M _ _)
  · have hv := Nat.card_congr
      (nextGraphIso _ _ (tutteDartLabel M) (tutteDartLabel_rotation M)).connectedComponentEquiv
    have hf := Nat.card_congr
      (nextGraphIso _ _ (tutteDartLabel M) (tutteDartLabel_face M)).connectedComponentEquiv
    change Nat.card (Vertex (tutteRotation M)) = Nat.card (tutteVertexGraph M).ConnectedComponent at hv
    change Nat.card (Face (tutteRotation M)) = Nat.card (tutteFaceGraph M).ConnectedComponent at hf
    rw [tutte_vertex_count] at hv
    rw [tutte_face_count] at hf
    simp only [Nat.card_eq_fintype_card] at hv hf
    change Fintype.card (Vertex (tutteRotation M)) + Fintype.card (Face (tutteRotation M)) = _
    rw [hv, hf]
    change (n : ℕ) + 2 + 2 * (n : ℕ) = 3 * (n : ℕ) + 2
    omega

def tutteDecorated {n : ℕ+} (M : Decorated n) : Decorated (tutteEdges n) :=
  (⟨tutteRotation M, tutteRotation_planar M⟩, tutteCrossed M)

/-- Concrete data of an occurrence encoding, before passage to rooted classes. -/
structure OccurrenceEncoding {n m : ℕ+} (M : Decorated n) (T : Decorated m) where
  darts : Dart m ≃ TutteSide M
  flip : ∀ a, darts (edgeFlip m a) = tutteFlip M (darts a)
  face : ∀ a, darts (faceRotation T.1.val a) = tutteNext M (darts a)
  crossed : ∀ a, a.1 ∈ T.2 ↔ ∃ t, darts a = .inl t
  root_eq : darts (root m) = .inl (root n, false)

def tutteEncoding {n : ℕ+} (M : Decorated n) : OccurrenceEncoding M (tutteDecorated M) where
  darts := tutteDartLabel M
  flip := tutteDartLabel_flip M
  face := tutteDartLabel_face M
  crossed := tutteDartLabel_crossed M
  root_eq := tutteDartLabel_root M

theorem isom_face {m : ℕ+} (T U : Decorated m) (p : Equiv.Perm (Dart m))
    (hf : ∀ a, p (edgeFlip m a) = edgeFlip m (p a))
    (hv : ∀ a, p (T.1.val a) = U.1.val (p a)) (a : Dart m) :
    p (faceRotation T.1.val a) = faceRotation U.1.val (p a) := by
  apply U.1.val.injective
  rw [← hv]
  change p (T.1.val (T.1.val.symm (edgeFlip m a))) =
    U.1.val (U.1.val.symm (edgeFlip m (p a)))
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, hf]

def OccurrenceEncoding.ofIsom {n m : ℕ+} {M : Decorated n} {T U : Decorated m}
    (enc : OccurrenceEncoding M U) (h : Isom T U) : OccurrenceEncoding M T := by
  choose p hr hf hv ha using h
  refine ⟨p.trans enc.darts, ?_, ?_, ?_, ?_⟩
  · intro a; change enc.darts (p (edgeFlip m a)) = _; rw [hf, enc.flip]; rfl
  · intro a; change enc.darts (p (faceRotation T.1.val a)) = _
    rw [isom_face T U p hf hv, enc.face]; rfl
  · intro a; exact (ha a).trans (enc.crossed (p a))
  · change enc.darts (p (root m)) = _; rw [hr, enc.root_eq]

def tutteClass {n : ℕ+} (M : Decorated n) : ST1.F (tutteEdges n) :=
  Quotient.mk _ (tutteDecorated M)

def tutteRepresentativeEncoding {n : ℕ+} (M : Decorated n) :
    OccurrenceEncoding M (representative (tutteClass M)) :=
  (tutteEncoding M).ofIsom (Quotient.exact (Quotient.out_eq (tutteClass M)))

#print axioms tutteRotation_planar
#print axioms tutteRepresentativeEncoding
end CriticalFK.P70
