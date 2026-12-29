import CriticalFK.P73RingReindex
import CriticalFK.P73FaceExtraction

noncomputable section
open scoped Classical
namespace CriticalFK.P73
open ST1 S03 Equiv P84

variable {n : ℕ+}

structure RootRing (T : Decorated n) (L : TriangleLoop T) (c : Dart n → Bool) (k l : ℕ) where
  G : RingData (retainedDarts (loopEdgeSet T L)ᶜ) (Fin (k+l))
  word : BaseRing k l
  a : G.a = submapFlip (loopEdgeSet T L)ᶜ
  p : G.p = submapBoundary T.1.val (loopEdgeSet T L)ᶜ
  s : G.s = cycP (k+l)
  w : G.w = word.val.val
  base_face : ∀ i, faceOf T.1 (G.base i).val ∈ loopFaceSet T L
  base_cross : ∀ i, (G.base i).val.1 ∉ T.2
  base_color : ∀ i, c (G.base i).val = G.w i
  first : ∀ i, i.val = 0 → (G.base i).val = edgeFlip n (root n)
  e : G.Y ≃ Dart n
  iso : Iso G.gFlip G.gNext (Sum.elim (fun x => x.val.1 ∈ T.2) (fun _ => True))
    (edgeFlip n) (faceRotation T.1.val) (dcr T) e
  out : ∀ x, e (.inl x) = x.val

variable {p : ℕ} {T : Decorated n} (h : IsDisk p T)
  {c : Dart n → Bool} (hc : IsColoring T c) (hb : c (root n) = true)
  (hn : faceOf T.1 (edgeFlip n (root n)) ≠ faceOf T.1 (root n))

def rootRing : RootRing T (rootTriangleLoop h hc hn) c
    (loopBaseCount h c (rootTriangleLoop h hc hn) true)
    (loopBaseCount h c (rootTriangleLoop h hc hn) false) := by
  let a := rootBlueTriangle h hc hn
  let C := forwardCut h hc a
  let he := forwardPeriod_count h hc a
  let G := reindexFinRing he C.ring
  have hcount : (Finset.univ.filter (fun i => G.w i = true)).card = loopBaseCount h c (forwardLoop a) true := by
    rw [reindexFinRing_count]
    exact forward_true_count h hc a
  let w : RingWord (loopBaseCount h c (forwardLoop a) true) (loopBaseCount h c (forwardLoop a) false) := ⟨G.w,hcount⟩
  have hbase : ∀ i, i.val = 0 → (G.base i).val = edgeFlip n (root n) := by
    intro i hi
    rw [reindexFinRing_base]
    change blueBase h (forwardAt h hc a (finCongr he.symm i)) = _
    have hj : (finCongr he.symm i).val = 0 := hi
    change triangleBase h (faceOf T.1 ((forwardBlue h hc)^[((finCongr he.symm i).val)] a).val.val) _ = _
    simp only [hj, Function.iterate_zero, id_eq]
    exact (triangleBase_unique h _ _ _ (blueTriangle_face h hc _ hn).symm (root_flip_not_crossed h)).symm
  have hw : ∀ i, i.val = 0 → w.val i = true := by
    intro i hi
    change G.w i = true
    have hb' : G.w i = c (G.base i).val := by
      rw [reindexFinRing_w, reindexFinRing_base]
      rfl
    rw [hb', hbase i hi]
    exact root_base_blue h hc hb
  refine ⟨G, ⟨w,hw⟩, reindexFinRing_a _ _, ?_, reindexFinRing_s _ _ rfl, rfl,
    ?_, ?_, ?_, hbase, (reindexFinRingEquiv he C.ring).trans C.F,
    (reindexFinRing_iso he C.ring _).trans (forwardCut_iso h hc a), fun _ => rfl⟩
  · rw [reindexFinRing_p]
    exact forwardCut_boundary h hc a
  · intro i
    change Fin (loopBaseCount h c (forwardLoop a) true + loopBaseCount h c (forwardLoop a) false) at i
    change faceOf T.1 (G.base i).val ∈ loopFaceSet T (forwardLoop a)
    rw [reindexFinRing_base]
    change faceOf T.1 (blueBase h (forwardAt h hc a _)) ∈ _
    rw [triangleBase_face]
    exact (mem_loopFaceSet _ _ _).mpr ⟨_, rfl,
      (forwardAt h hc a _).val.property, forwardAt_loop h hc a _⟩
  · intro i
    change Fin (loopBaseCount h c (forwardLoop a) true + loopBaseCount h c (forwardLoop a) false) at i
    change (G.base i).val.1 ∉ T.2
    rw [reindexFinRing_base]
    exact triangleBase_uncrossed h _ (crossed_not_boundary h (forwardAt h hc a _).val.property)
  · intro i
    change Fin (loopBaseCount h c (forwardLoop a) true + loopBaseCount h c (forwardLoop a) false) at i
    change c (G.base i).val = G.w i
    rw [reindexFinRing_base, reindexFinRing_w]
    rfl

#print axioms rootRing
end CriticalFK.P73
