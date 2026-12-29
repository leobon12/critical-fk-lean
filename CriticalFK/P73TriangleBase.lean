import CriticalFK.P73LoopAdvance

noncomputable section
open scoped Classical
namespace CriticalFK.P73
open ST1 S03 Equiv

variable {n : ℕ+} {p : ℕ} {T : Decorated n}

theorem triangle_base_unique (h : IsDisk p T) (f : Face T.1.val)
    (hf : f ≠ faceOf T.1 (root n)) :
    ∃! a : Dart n, faceOf T.1 a = f ∧ a.1 ∉ T.2 := by
  have hdeg := h.2.2.2.1 f hf
  have hh := Finset.card_filter_add_card_filter_not (s := faceDarts T.1 f) (fun a => a.1 ∈ T.2)
  have hcard : ((faceDarts T.1 f).filter (fun a => a.1 ∉ T.2)).card = 1 := by
    change crossedDegree T f + _ = faceDegree T.1 f at hh
    omega
  simpa only [faceDarts, Finset.mem_filter, Finset.mem_univ, true_and] using
    Finset.card_eq_one_iff_existsUnique.mp hcard

def triangleBase (h : IsDisk p T) (f : Face T.1.val)
    (hf : f ≠ faceOf T.1 (root n)) : Dart n := (triangle_base_unique h f hf).exists.choose

theorem triangleBase_face (h : IsDisk p T) (f : Face T.1.val)
    (hf : f ≠ faceOf T.1 (root n)) : faceOf T.1 (triangleBase h f hf) = f :=
  (triangle_base_unique h f hf).exists.choose_spec.1

theorem triangleBase_uncrossed (h : IsDisk p T) (f : Face T.1.val)
    (hf : f ≠ faceOf T.1 (root n)) : (triangleBase h f hf).1 ∉ T.2 :=
  (triangle_base_unique h f hf).exists.choose_spec.2

theorem triangleBase_unique (h : IsDisk p T) (f : Face T.1.val)
    (hf : f ≠ faceOf T.1 (root n)) (a : Dart n) (ha : faceOf T.1 a = f) (hx : a.1 ∉ T.2) :
    a = triangleBase h f hf := (triangle_base_unique h f hf).unique ⟨ha, hx⟩
      ⟨triangleBase_face h f hf, triangleBase_uncrossed h f hf⟩

theorem triangle_blue_unique (h : IsDisk p T) {c : Dart n → Bool} (hc : IsColoring T c)
    (f : Face T.1.val) (hf : f ≠ faceOf T.1 (root n)) :
    ∃! a : BlueCrossed T c, faceOf T.1 a.val.val = f := by
  have hcross := (h.2.2.2.1 f hf).2
  have hpos : ((faceDarts T.1 f).filter (fun a => a.1 ∈ T.2)).Nonempty :=
    Finset.card_pos.mp (by change 0 < crossedDegree T f; omega)
  obtain ⟨x, hx⟩ := hpos
  have hxf : faceOf T.1 x = f := by simpa only [faceDarts, Finset.mem_filter,
    Finset.mem_univ, true_and] using (Finset.mem_filter.mp hx).1
  let a : CrossedDart T := ⟨x, (Finset.mem_filter.mp hx).2⟩
  have hex : ∃ a : BlueCrossed T c, faceOf T.1 a.val.val = f := by
    cases ha : c x
    · have hb : c (triangleMate h a).val = true := by
        rw [triangleMate_color_eq h hc]
        exact congrArg Bool.not ha
      exact ⟨⟨triangleMate h a, hb⟩, (triangleMate_face h a).trans hxf⟩
    · exact ⟨⟨a, ha⟩, hxf⟩
  obtain ⟨b, hb⟩ := hex
  refine ⟨b, hb, ?_⟩
  intro d hd
  apply Subtype.ext
  rcases (triangle_face_eq_iff h b.val d.val).mp (hb.trans hd.symm) with he | he
  · exact he
  · have hne := triangleMate_color h hc b.val
    rw [← he, b.property, d.property] at hne
    exact (hne rfl).elim

def blueTriangle (h : IsDisk p T) {c : Dart n → Bool} (hc : IsColoring T c)
    (f : Face T.1.val) (hf : f ≠ faceOf T.1 (root n)) : BlueCrossed T c :=
  (triangle_blue_unique h hc f hf).exists.choose

theorem blueTriangle_face (h : IsDisk p T) {c : Dart n → Bool} (hc : IsColoring T c)
    (f : Face T.1.val) (hf : f ≠ faceOf T.1 (root n)) :
    faceOf T.1 (blueTriangle h hc f hf).val.val = f :=
  (triangle_blue_unique h hc f hf).exists.choose_spec

def loopBaseEquiv (h : IsDisk p T) (L : TriangleLoop T) :
    {f : Face T.1.val // f ∈ loopFaceSet T L} ≃
      {a : Dart n // faceOf T.1 a ∈ loopFaceSet T L ∧ a.1 ∉ T.2} where
  toFun f := ⟨triangleBase h f.val (fun he => boundary_not_loopFaceSet h L (he ▸ f.property)),
    by rw [triangleBase_face]; exact f.property,
    triangleBase_uncrossed h _ _⟩
  invFun a := ⟨faceOf T.1 a.val, a.property.1⟩
  left_inv f := Subtype.ext (triangleBase_face h _ (fun he => boundary_not_loopFaceSet h L (he ▸ f.property)))
  right_inv a := Subtype.ext (triangleBase_unique h _
    (fun he => boundary_not_loopFaceSet h L (he ▸ a.property.1)) a.val rfl a.property.2).symm

#print axioms triangle_blue_unique
#print axioms loopBaseEquiv
end CriticalFK.P73
