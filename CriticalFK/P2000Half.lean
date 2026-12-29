import CriticalFK.P1490Map
import CriticalFK.P1817Conf

/-! P2000: every embedded disk of positive perimeter is, after a reflection of its map if it is red, a blue embedded disk (`Half`). -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2000
open ST1 S03 I01 P490

variable {n : ℕ+} {M N : Decorated n}

/-- The same disk with blue boundary in the map N; flags are carried by Q, points by h. -/
structure Half (D : EmbeddedDisk M) (s w : Bool) where
  N : Decorated n
  Q : ST1.Flag n ≃ ST1.Flag n
  h : FlagSphere M.1.val ≃ₜ FlagSphere N.1.val
  dart : DiskDart D.filling.2 → TutteSide N
  anchor : ST1.Flag n
  geo : P506.DiskGeometry (⟨D.filling,dart,anchor,s⟩ : EmbeddedDisk N)
  map : ∀ t p, h (flagInclusion _ t p) = flagInclusion _ (Q t) (if w then P1817.turn p else p)
  turn : ∀ i t, Q (across M.1.val i t) = across N.1.val (if w then Fin.rev i else i) (Q t)
  flag : ∀ a t, D.dart a = .inl t → dart a = .inl (Q t)
  tri : ∀ a q, D.dart a = .inr q → ∃ r, dart a = .inr r
  side : ∀ a, h '' tutteSideTrace M (D.dart a) = tutteSideTrace N (dart a)
  org : ∀ a, h (sideOrigin M (D.dart a)) = sideOrigin N (dart a)

def Half.same {D : EmbeddedDisk M} (h : P506.DiskGeometry D) : Half D D.blue false where
  N := M
  Q := Equiv.refl _
  h := Homeomorph.refl _
  dart := D.dart
  anchor := D.anchor
  geo := h
  map _ _ := rfl
  turn _ _ := rfl
  flag _ _ h := h
  tri _ q h := ⟨q,h⟩
  side _ := image_id _
  org _ := rfl

section mirror
variable (m : P1817.Mirror M N)
include m

theorem mirror_seam (t : ST1.Flag n) : m.Q (seam M t) = seam N (m.Q t) := by
  unfold seam
  by_cases h : t.1.1 ∈ M.2
  · rw [ite_eq_left h,ite_eq_right fun h1 => (m.occ t).1 h1 h,m.zero]
  · rw [ite_eq_right h,ite_eq_left ((m.occ t).2 h),m.two]

theorem mirror_other (t : ST1.Flag n) : m.Q (P70.otherSeam M t) = P70.otherSeam N (m.Q t) := by
  unfold P70.otherSeam
  by_cases h : t.1.1 ∈ M.2
  · rw [ite_eq_left h,ite_eq_right fun h1 => (m.occ t).1 h1 h,m.two]
  · rw [ite_eq_right h,ite_eq_left ((m.occ t).2 h),m.zero]

theorem mirror_first (t : ST1.Flag n) : P70.firstFlag N (m.Q t) ↔ P70.firstFlag M t := by
  rw [first_iff,first_iff,m.bit,m.occ]
  cases t.2 <;> by_cases h : t.1.1 ∈ M.2 <;> simp [h]

/-- The mirror on the Tutte sides. -/
def mside : TutteSide M → TutteSide N
  | .inl t => .inl (m.Q t)
  | .inr q => .inr (triangleOf N (m.Q (triangleFlag M q)))

theorem mside_tri (t : ST1.Flag n) : mside m (.inr (triangleOf M t)) = .inr (triangleOf N (m.Q t)) := by
  change Sum.inr (triangleOf N (m.Q (triangleFlag M (triangleOf M t)))) = _
  by_cases h : P70.firstFlag M t
  · rw [P70.triangleFlag_of_first M t h]
  · rw [P70.triangleFlag_of_second M t h,mirror_seam m,P70.triangleOf_seam]

theorem mside_flag (q : TutteTriangle M) : triangleFlag N (triangleOf N (m.Q (triangleFlag M q))) = m.Q (triangleFlag M q) :=
  P70.triangleFlag_of_first N _ ((mirror_first m _).2 (P70.triangleFlag_first M q))

theorem mside_inj : Function.Injective (mside m) := by
  rintro (t | q) (u | r) h
  · exact congrArg Sum.inl (m.Q.injective (Sum.inl.inj h))
  · cases h
  · cases h
  · have h1 := congrArg (triangleFlag N) (Sum.inr.inj h)
    rw [mside_flag,mside_flag] at h1
    have h2 := congrArg (triangleOf M) (m.Q.injective h1)
    rw [P70.triangleOf_triangleFlag,P70.triangleOf_triangleFlag] at h2
    rw [h2]

theorem mside_flip (a : TutteSide M) : mside m (tutteFlip M a) = tutteFlip N (mside m a) := by
  rcases a with t | q
  · exact congrArg Sum.inl (m.one t)
  · change mside m (.inr (triangleOf M (P70.otherSeam M (triangleFlag M q)))) =
      .inr (triangleOf N (P70.otherSeam N (triangleFlag N (triangleOf N (m.Q (triangleFlag M q))))))
    rw [mside_tri,mside_flag,mirror_other]

theorem mside_next (a : TutteSide M) : mside m (tutteNext M a) = tutteNext N (mside m a) := by
  rcases a with t | q
  · by_cases h : P70.firstFlag M t
    · rw [P70.tutteNext_first M t h]
      change Sum.inl (m.Q (seam M t)) = tutteNext N (.inl (m.Q t))
      rw [P70.tutteNext_first N _ ((mirror_first m t).2 h),mirror_seam]
    · rw [P70.tutteNext_second M t h,mside_tri]
      exact (P70.tutteNext_second N _ (mt (mirror_first m t).1 h)).symm
  · change Sum.inl (m.Q (triangleFlag M q)) = Sum.inl (triangleFlag N (triangleOf N (m.Q (triangleFlag M q))))
    rw [mside_flag]

omit m in
theorem turn_cr (b : Bool) : P1817.turn (triangleCorner (if b then 2 else 0)) = triangleCorner (if !b then 2 else 0) := by
  cases b <;> exact Subtype.ext (by simp [P1817.turn,triangleCorner])

theorem mside_org (a : TutteSide M) : m.conf (sideOrigin M a) = sideOrigin N (mside m a) := by
  rcases a with t | q
  · change m.conf (flagInclusion M.1.val t _) = flagInclusion N.1.val (m.Q t) (triangleCorner (if (m.Q t).2 then 2 else 0))
    rw [m.conf_apply,turn_cr,m.bit]
  · change m.conf (flagInclusion M.1.val (seam M (triangleFlag M q)) _) =
      flagInclusion N.1.val (seam N (triangleFlag N (triangleOf N (m.Q (triangleFlag M q)))))
        (triangleCorner (if (triangleFlag N (triangleOf N (m.Q (triangleFlag M q)))).2 then 2 else 0))
    rw [m.conf_apply,turn_cr,mside_flag,m.bit,mirror_seam]

theorem conf_side (t : ST1.Flag n) (i : Fin 3) : m.conf '' (flagInclusion M.1.val t '' {p | barycentric p i = 0}) =
    flagInclusion N.1.val (m.Q t) '' {p | barycentric p (Fin.rev i) = 0} := by
  have hb : ∀ p : Triangle, ∀ i, barycentric p i = 0 → barycentric (P1817.turn p) (Fin.rev i) = 0 := by
    intro p i h
    obtain ⟨h0,h1,h2⟩ := P1817.turn_swaps p
    fin_cases i
    · exact h0 h
    · exact h1 h
    · exact h2 h
  ext z; constructor
  · rintro ⟨_,⟨p,hp,rfl⟩,rfl⟩; exact ⟨P1817.turn p,hb p i hp,(m.conf_apply t p).symm⟩
  · rintro ⟨p,hp,rfl⟩
    refine ⟨_,⟨P1817.turn p,?_,rfl⟩,by rw [m.conf_apply,P1817.turn_turn]⟩
    have := hb p _ hp
    rwa [Fin.rev_rev] at this

theorem mside_side (a : TutteSide M) : m.conf '' tutteSideTrace M a = tutteSideTrace N (mside m a) := by
  rcases a with t | q
  · exact conf_side m t 1
  · have e : Fin.rev (if (triangleFlag M q).1.1 ∈ M.2 then (2:Fin 3) else 0) = if (m.Q (triangleFlag M q)).1.1 ∈ N.2 then 2 else 0 := by
      by_cases h : (triangleFlag M q).1.1 ∈ M.2
      · rw [ite_eq_left h,ite_eq_right fun h1 => (m.occ _).1 h1 h]; rfl
      · rw [ite_eq_right h,ite_eq_left ((m.occ _).2 h)]; rfl
    change m.conf '' (_ '' {p | barycentric p (if (triangleFlag M q).1.1 ∈ M.2 then (2:Fin 3) else 0) = 0} ∪
      _ '' {p | barycentric p (if (triangleFlag M q).1.1 ∈ M.2 then (2:Fin 3) else 0) = 0}) =
      flagInclusion N.1.val (triangleFlag N (triangleOf N (m.Q (triangleFlag M q)))) ''
        {p | barycentric p (if (triangleFlag N (triangleOf N (m.Q (triangleFlag M q)))).1.1 ∈ N.2 then 2 else 0) = 0} ∪
      flagInclusion N.1.val (seam N (triangleFlag N (triangleOf N (m.Q (triangleFlag M q))))) ''
        {p | barycentric p (if (triangleFlag N (triangleOf N (m.Q (triangleFlag M q)))).1.1 ∈ N.2 then 2 else 0) = 0}
    rw [mside_flag,image_union,conf_side,conf_side,e,mirror_seam]

end mirror

/-- The reflected disk has the other colour. -/
def Half.mirror {D : EmbeddedDisk M} (h : P506.DiskGeometry D) (m : P1817.Mirror M N) : Half D (!D.blue) true where
  N := N
  Q := m.Q
  h := m.conf
  dart a := mside m (D.dart a)
  anchor := m.Q D.anchor
  geo := by
    refine ⟨(mside_inj m).comp h.injective,fun a => ?_,fun a ha => ?_,fun a => (h.crossed a).trans ?_,fun a => ?_,fun i a ha => ?_⟩
    · exact (congrArg (mside m) (h.flip a)).trans (mside_flip m _)
    · exact (congrArg (mside m) (h.next a ha)).trans (mside_next m _)
    · change _ ↔ ∃ t, mside m (D.dart a) = .inl t
      cases D.dart a with
      | inl t => exact iff_of_true ⟨t,rfl⟩ ⟨_,rfl⟩
      | inr q => exact iff_of_false (by rintro ⟨t,h⟩; cases h) (by rintro ⟨t,h⟩; cases h)
    · exact (mside_org m _).symm.trans ((congrArg m.conf (h.turn a)).trans (mside_org m _))
    · obtain ⟨q,h1,h2⟩ := h.colour i a ha
      refine ⟨_,congrArg (mside m) h1,?_⟩
      rw [mside_flag,m.bit,h2]
  map _ _ := rfl
  turn i t := by
    fin_cases i
    · exact m.zero t
    · exact m.one t
    · exact m.two t
  flag a t h := congrArg (mside m) h
  tri a q h := ⟨_,congrArg (mside m) h⟩
  side a := mside_side m _
  org a := mside_org m _

/-- **Every embedded disk is a blue one, after a reflection if it is red.** -/
theorem exists_half {D : EmbeddedDisk M} (h : P506.DiskGeometry D) : Nonempty (Half D true (!D.blue)) := by
  cases hb : D.blue with
  | true => have := Half.same h; rw [hb] at this; exact ⟨this⟩
  | false =>
    obtain ⟨m⟩ := P1817.mirror_dual M
    have := Half.mirror h m; rw [hb] at this; exact ⟨this⟩

end CriticalFK.P2000
