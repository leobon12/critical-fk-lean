import CriticalFK.P73TriangleBase
import CriticalFK.P73CutComponentDisk

noncomputable section
open scoped Classical
namespace CriticalFK.P73
open ST1 S03 Equiv SimpleGraph

variable {n : ℕ+} {p : ℕ} {T : Decorated n}

theorem loopFace_ne_boundary (h : IsDisk p T) (L : TriangleLoop T)
    (f : Face T.1.val) (hf : f ∈ loopFaceSet T L) : f ≠ faceOf T.1 (root n) :=
  fun he => boundary_not_loopFaceSet h L (he ▸ hf)

def loopBlueFaceEquiv (h : IsDisk p T) {c : Dart n → Bool} (hc : IsColoring T c)
    (L : TriangleLoop T) :
    {a : BlueCrossed T c // (loopGraph T).connectedComponentMk a.val = L} ≃
      {f : Face T.1.val // f ∈ loopFaceSet T L} where
  toFun a := ⟨faceOf T.1 a.val.val.val,
    (mem_loopFaceSet T L _).mpr ⟨_, rfl, a.val.val.property, a.property⟩⟩
  invFun f := ⟨blueTriangle h hc f.val (loopFace_ne_boundary h L f.val f.property), by
    obtain ⟨x, hxf, hx⟩ := (mem_loopFaceSet T L f.val).mp f.property
    exact (inTriangleLoop_of_face T L hx (blueTriangle h hc f.val
      (loopFace_ne_boundary h L f.val f.property)).val.property
      (hxf.trans (blueTriangle_face h hc f.val
        (loopFace_ne_boundary h L f.val f.property)).symm)).choose_spec⟩
  left_inv a := by
    apply Subtype.ext
    change blueTriangle h hc (faceOf T.1 a.val.val.val)
      (crossed_not_boundary h a.val.val.property) = a.val
    exact (triangle_blue_unique h hc _
      (crossed_not_boundary h a.val.val.property)).unique
      (blueTriangle_face h hc _ (crossed_not_boundary h a.val.val.property)) rfl
  right_inv f := Subtype.ext (blueTriangle_face h hc _ (loopFace_ne_boundary h L _ f.property))

def loopBaseColor (h : IsDisk p T) (c : Dart n → Bool) (L : TriangleLoop T)
    (f : {f : Face T.1.val // f ∈ loopFaceSet T L}) : Bool :=
  c (triangleBase h f.val (loopFace_ne_boundary h L f.val f.property))

def loopBaseCount (h : IsDisk p T) (c : Dart n → Bool) (L : TriangleLoop T) (b : Bool) : ℕ :=
  (Finset.univ.filter (fun f => loopBaseColor h c L f = b)).card

theorem loopBaseCount_add (h : IsDisk p T) (c : Dart n → Bool) (L : TriangleLoop T) :
    loopBaseCount h c L true + loopBaseCount h c L false = (loopFaceSet T L).card := by
  have he := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset {f : Face T.1.val // f ∈ loopFaceSet T L}))
    (fun f => loopBaseColor h c L f = true)
  simpa only [loopBaseCount, Bool.not_eq_true, Finset.card_univ, Fintype.card_coe] using he

def loopBasesColorEquiv (h : IsDisk p T) (c : Dart n → Bool) (L : TriangleLoop T) (b : Bool) :
    {f : {f : Face T.1.val // f ∈ loopFaceSet T L} // loopBaseColor h c L f = b} ≃
      {a : Dart n // faceOf T.1 a ∈ loopFaceSet T L ∧ a.1 ∉ T.2 ∧ c a = b} :=
by
  let e : {f : {f : Face T.1.val // f ∈ loopFaceSet T L} // loopBaseColor h c L f = b} ≃
      {a : {a : Dart n // faceOf T.1 a ∈ loopFaceSet T L ∧ a.1 ∉ T.2} // c a.val = b} :=
    (loopBaseEquiv h L).subtypeEquiv (fun _ => Iff.rfl)
  exact e.trans
    { toFun := fun a => ⟨a.val.val, a.val.property.1, a.val.property.2, a.property⟩
      invFun := fun a => ⟨⟨a.val, a.property.1, a.property.2.1⟩, a.property.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

theorem loopBaseCount_card (h : IsDisk p T) (c : Dart n → Bool) (L : TriangleLoop T) (b : Bool) :
    loopBaseCount h c L b =
      Nat.card {a : Dart n // faceOf T.1 a ∈ loopFaceSet T L ∧ a.1 ∉ T.2 ∧ c a = b} := by
  have he := Nat.card_congr (loopBasesColorEquiv h c L b)
  simpa only [loopBaseCount, Nat.card_eq_fintype_card, Fintype.card_subtype,
    Finset.filter_mem_eq_inter] using he

theorem root_base_blue {c : Dart n → Bool} (h : IsDisk p T) (hc : IsColoring T c)
    (hb : c (root n) = true) : c (edgeFlip n (root n)) = true := by
  have he : c (root n) = c (edgeFlip n (root n)) :=
    not_not.mp (fun hn => root_not_crossed h ((hc.2 _).mpr hn))
  exact he.symm.trans hb

theorem root_loop_base (h : IsDisk p T) (L : TriangleLoop T)
    (hL : faceOf T.1 (edgeFlip n (root n)) ∈ loopFaceSet T L) :
    triangleBase h (faceOf T.1 (edgeFlip n (root n)))
      (loopFace_ne_boundary h L _ hL) = edgeFlip n (root n) :=
  (triangleBase_unique h _ _ _ rfl (root_flip_not_crossed h)).symm

theorem loopBaseCount_blue_pos (h : IsDisk p T) {c : Dart n → Bool} (hc : IsColoring T c)
    (hb : c (root n) = true) (L : TriangleLoop T)
    (hL : faceOf T.1 (edgeFlip n (root n)) ∈ loopFaceSet T L) :
    0 < loopBaseCount h c L true := by
  unfold loopBaseCount
  apply Finset.card_pos.mpr
  refine ⟨⟨faceOf T.1 (edgeFlip n (root n)), hL⟩, ?_⟩
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _, ?_⟩
  change c (triangleBase h (faceOf T.1 (edgeFlip n (root n))) _) = true
  rw [root_loop_base h L hL]
  exact root_base_blue h hc hb

#print axioms loopBaseCount_card
#print axioms loopBaseCount_blue_pos
end CriticalFK.P73
