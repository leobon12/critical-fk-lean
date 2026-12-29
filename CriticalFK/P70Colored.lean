import CriticalFK.P70Realization

noncomputable section
open scoped Classical
namespace CriticalFK.P70
open ST1 S03

def sideColor {n : ℕ+} (M : Decorated n) : TutteSide M → Bool
  | .inl t => !t.2
  | .inr q => !(triangleFlag M q).2

theorem sideColor_vertex {n : ℕ+} (M : Decorated n) (a : TutteSide M) :
    sideColor M a = (sideVertex M a).isLeft := by
  cases a with
  | inl t => cases hb : t.2 <;> simp [sideColor, sideVertex, hb]
  | inr q => cases hb : (triangleFlag M q).2 <;> simp [sideColor, sideVertex, hb]

theorem sideColor_rotate {n : ℕ+} (M : Decorated n) (a : TutteSide M) :
    sideColor M (tutteRotate M a) = sideColor M a := by
  rw [sideColor_vertex, sideVertex_rotate, ← sideColor_vertex]

theorem sideColor_flip {n : ℕ+} (M : Decorated n) (a : TutteSide M) :
    sideColor M a ≠ sideColor M (tutteFlip M a) ↔ ∃ t, a = .inl t := by
  cases a with
  | inl t => cases hb : t.2 <;> simp [sideColor, tutteFlip, across_bit, hb]
  | inr q =>
    change (Bool.not (triangleFlag M q).2 ≠
      Bool.not (triangleFlag M (triangleOf M (otherSeam M (triangleFlag M q)))).2) ↔ _
    rw [triangleFlag_otherSeam]
    simp

theorem OccurrenceEncoding.rotation {n m : ℕ+} {M : Decorated n} {T : Decorated m}
    (enc : OccurrenceEncoding M T) (a : Dart m) :
    enc.darts (T.1.val a) = tutteRotate M (enc.darts a) := by
  have hs : ∀ b, enc.darts (T.1.val.symm b) =
      tutteNext M (tutteFlip M (enc.darts b)) := by
    intro b
    have hb := enc.face (edgeFlip m b)
    rw [enc.flip] at hb
    change enc.darts (T.1.val.symm (edgeFlip m (edgeFlip m b))) = _ at hb
    simpa only [edgeFlip_apply, Bool.not_not, Prod.eta] using hb
  have he := hs (T.1.val a)
  rw [Equiv.symm_apply_apply] at he
  calc
    enc.darts (T.1.val a) = tutteRotate M (tutteNext M (tutteFlip M (enc.darts (T.1.val a)))) := by
      rw [tutteRotate_apply, tutteNext_cube, tutteFlip_involutive]
    _ = tutteRotate M (enc.darts a) := congrArg (tutteRotate M) he.symm

theorem card_filter_equiv {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (p : α → Prop) (q : β → Prop)
    (he : ∀ a, p a ↔ q (e a)) :
    (Finset.univ.filter p).card = (Finset.univ.filter q).card := by
  apply Finset.card_bij (fun a _ => e a)
  · intro a ha
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using
      (he a).mp (Finset.mem_filter.mp ha).2
  · intro a _ b _ h; exact e.injective h
  · intro b hb
    refine ⟨e.symm b, ?_, e.apply_symm_apply b⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
    exact (he (e.symm b)).mpr (by simpa using hb)

theorem tutte_face_two_crossed {n : ℕ+} (M : Decorated n) (q : TutteTriangle M) :
    (Finset.univ.filter (fun a : TutteSide M =>
      sideTriangle M a = q ∧ ∃ t, a = .inl t)).card = 2 := by
  have he : Finset.univ.filter (fun a : TutteSide M =>
      sideTriangle M a = q ∧ ∃ t, a = .inl t) =
      {Sum.inl (triangleFlag M q), Sum.inl (seam M (triangleFlag M q))} := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    cases a with
    | inl t =>
      simp only [sideTriangle, Sum.inl.injEq, exists_eq', and_true]
      calc
        triangleOf M t = q ↔ triangleOf M (triangleFlag M q) = triangleOf M t := by
          rw [triangleOf_triangleFlag, eq_comm]
        _ ↔ t = triangleFlag M q ∨ t = seam M (triangleFlag M q) := triangleOf_eq_iff _ _ _
    | inr r => simp
  rw [he]
  simp [(seam_ne M _).symm]

def OccurrenceEncoding.faces {n m : ℕ+} {M : Decorated n} {T : Decorated m}
    (enc : OccurrenceEncoding M T) : Face T.1.val ≃ TutteTriangle M :=
  (nextGraphIso _ _ enc.darts enc.face).connectedComponentEquiv.trans (tutteFaceEquivTriangle M)

theorem OccurrenceEncoding.face_mk {n m : ℕ+} {M : Decorated n} {T : Decorated m}
    (enc : OccurrenceEncoding M T) (a : Dart m) :
    enc.faces (faceOf T.1 a) = sideTriangle M (enc.darts a) := rfl

theorem OccurrenceEncoding.colored {n m : ℕ+} {M : Decorated n} {T : Decorated m}
    (enc : OccurrenceEncoding M T) : IsColoredSphere T := by
  constructor
  · intro f
    have he : ∀ a, faceOf T.1 a = f ↔ sideTriangle M (enc.darts a) = enc.faces f := by
      intro a
      rw [← enc.faces.injective.eq_iff, enc.face_mk]
    constructor
    · have ht := tutte_face_three_sides M (enc.faces f)
      rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card] at ht
      unfold faceDegree faceDarts
      rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
      exact (Nat.card_congr (Equiv.subtypeEquiv enc.darts he)).trans ht
    · unfold crossedDegree faceDarts
      rw [Finset.filter_filter]
      have ht := tutte_face_two_crossed M (enc.faces f)
      rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card] at ht ⊢
      exact (Nat.card_congr (Equiv.subtypeEquiv enc.darts
        (fun a => and_congr (he a) (enc.crossed a)))).trans ht
  · refine ⟨fun a => sideColor M (enc.darts a), ⟨?_, ?_⟩, ?_, ?_⟩
    · intro a; dsimp only; rw [enc.rotation, sideColor_rotate]
    · intro a; dsimp only; rw [enc.flip, sideColor_flip]; exact enc.crossed a
    · dsimp only; rw [enc.root_eq]; rfl
    · dsimp only; rw [enc.flip, enc.root_eq]
      simp [tutteFlip, sideColor, across_one]

def tutteSphere {n : ℕ+} (M : Decorated n) : ColoredSphere :=
  ⟨tutteEdges n, tutteClass M, (tutteRepresentativeEncoding M).colored⟩

theorem tutteSphere_relation {n : ℕ+} (M : Decorated n) : TutteRelation M (tutteSphere M) := by
  exact ⟨(tutteRepresentativeEncoding M).darts, (tutteRepresentativeEncoding M).flip,
    (tutteRepresentativeEncoding M).face, (tutteRepresentativeEncoding M).crossed,
    (tutteRepresentativeEncoding M).root_eq⟩

theorem tutteSphere_volume {n : ℕ+} (M : Decorated n) : sphereVolume (tutteSphere M) = 2 * (n : ℕ) :=
  relation_volume M _ (tutteSphere_relation M)

theorem tutteSphere_loops {n : ℕ+} (M : Decorated n) :
    sphereLoops (tutteSphere M) = interfaceCount M.1.val M.2 :=
  relation_loop_count M _ (tutteSphere_relation M)

#print axioms tutteSphere_relation
#print axioms tutteSphere_volume
#print axioms tutteSphere_loops
end CriticalFK.P70
