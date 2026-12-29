import CriticalFK.P2009Run
import CriticalFK.P1817Conf

/-! P2009: the mirror image of an embedded disk in the dual map. The colours are exchanged, the conformal map `Mirror.conf` carries
cell to cell and slot to slot. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2009
open ST1 I01 S03 P490 P506 P1817

variable {n : ℕ+} {x y : Decorated n} (m : Mirror x y)

theorem mir_seam (t : ST1.Flag n) : m.Q (seam x t) = seam y (m.Q t) := by
  unfold seam
  by_cases h : t.1.1 ∈ x.2
  · rw [ite_eq_left h, ite_eq_right fun h' => (m.occ t).1 h' h]; exact m.zero t
  · rw [ite_eq_right h, ite_eq_left ((m.occ t).2 h)]; exact m.two t

theorem mir_other (t : ST1.Flag n) : m.Q (P70.otherSeam x t) = P70.otherSeam y (m.Q t) := by
  unfold P70.otherSeam
  by_cases h : t.1.1 ∈ x.2
  · rw [ite_eq_left h, ite_eq_right fun h' => (m.occ t).1 h' h]; exact m.two t
  · rw [ite_eq_right h, ite_eq_left ((m.occ t).2 h)]; exact m.zero t

theorem mir_first (t : ST1.Flag n) : P70.firstFlag y (m.Q t) ↔ P70.firstFlag x t := by
  rw [first_iff, first_iff, m.bit, m.occ]
  cases t.2 <;> by_cases h : t.1.1 ∈ x.2 <;> simp [h]

/-- The mirror on the sides of the triangulation. -/
def mirSide : TutteSide x → TutteSide y
  | .inl t => .inl (m.Q t)
  | .inr q => .inr (triangleOf y (m.Q (triangleFlag x q)))

theorem mir_flag (q : TutteTriangle x) : triangleFlag y (triangleOf y (m.Q (triangleFlag x q))) = m.Q (triangleFlag x q) :=
  P70.triangleFlag_of_first y _ ((mir_first m _).2 (P70.triangleFlag_first x q))

theorem mir_triangle (t : ST1.Flag n) : triangleOf y (m.Q (triangleFlag x (triangleOf x t))) = triangleOf y (m.Q t) := by
  by_cases h : P70.firstFlag x t
  · rw [P70.triangleFlag_of_first x t h]
  · rw [P70.triangleFlag_of_second x t h, mir_seam, P70.triangleOf_seam]

theorem mir_inj : Function.Injective (mirSide m) := by
  rintro (t | q) (u | r) h
  · exact congrArg _ (m.Q.injective (Sum.inl.inj h))
  · cases h
  · cases h
  · have h1 := congrArg (triangleFlag y) (Sum.inr.inj h)
    rw [mir_flag, mir_flag] at h1
    rw [← P70.triangleOf_triangleFlag x q, ← P70.triangleOf_triangleFlag x r, m.Q.injective h1]

theorem mir_flip (a : TutteSide x) : mirSide m (tutteFlip x a) = tutteFlip y (mirSide m a) := by
  rcases a with t | q
  · exact congrArg Sum.inl (m.one t)
  · change Sum.inr (triangleOf y (m.Q (triangleFlag x (triangleOf x (P70.otherSeam x (triangleFlag x q)))))) = _
    change _ = tutteFlip y (.inr (triangleOf y (m.Q (triangleFlag x q))))
    rw [mir_triangle, mir_other, P70.tutteFlip_triangleOf]

theorem mir_next (a : TutteSide x) : mirSide m (tutteNext x a) = tutteNext y (mirSide m a) := by
  rcases a with t | q
  · change _ = tutteNext y (.inl (m.Q t))
    by_cases h : P70.firstFlag x t
    · rw [P70.tutteNext_first x t h, P70.tutteNext_first y _ ((mir_first m t).2 h)]
      exact congrArg Sum.inl (mir_seam m t)
    · rw [P70.tutteNext_second x t h, P70.tutteNext_second y _ (fun h' => h ((mir_first m t).1 h'))]
      exact congrArg Sum.inr (mir_triangle m t)
  · change Sum.inl (m.Q (triangleFlag x q)) = Sum.inl (triangleFlag y (triangleOf y (m.Q (triangleFlag x q))))
    rw [mir_flag]

theorem turn_corner (i : Fin 3) : turn (triangleCorner i) = triangleCorner (Fin.rev i) := by
  fin_cases i <;> exact Subtype.ext (by simp [turn, triangleCorner])

theorem mir_origin (a : TutteSide x) : m.conf (sideOrigin x a) = sideOrigin y (mirSide m a) := by
  have hc : ∀ b : Bool, Fin.rev (cr b) = cr (!b) := by decide
  rcases a with t | q
  · change _ = sideOrigin y (.inl (m.Q t))
    rw [origin_inl, origin_inl]
    refine (m.conf_apply _ _).trans ?_
    rw [turn_corner, hc, m.bit]
  · change _ = sideOrigin y (.inr (triangleOf y (m.Q (triangleFlag x q))))
    rw [origin_inr, origin_inr, mir_flag, ← mir_seam, m.bit]
    refine (m.conf_apply _ _).trans ?_
    rw [turn_corner, hc]

theorem turn_image (i : Fin 3) : turn '' {p | barycentric p i = 0} = {p | barycentric p (Fin.rev i) = 0} := by
  have h : ∀ i p, barycentric p i = 0 → barycentric (turn p) (Fin.rev i) = 0 := fun i p hp => by
    obtain ⟨h0, h1, h2⟩ := turn_swaps p
    fin_cases i
    · exact h0 hp
    · exact h1 hp
    · exact h2 hp
  ext p; constructor
  · rintro ⟨q, hq, rfl⟩; exact h i q hq
  · intro hp
    have := h _ p hp
    rw [Fin.rev_rev] at this
    exact ⟨turn p, this, turn_turn p⟩

theorem conf_part (t : ST1.Flag n) (A : Set Triangle) :
    m.conf '' (flagInclusion x.1.val t '' A) = flagInclusion y.1.val (m.Q t) '' (turn '' A) := by
  rw [image_image, image_image]; rfl

theorem mir_trace (a : TutteSide x) : m.conf '' tutteSideTrace x a = tutteSideTrace y (mirSide m a) := by
  rcases a with t | q
  · refine (conf_part m t _).trans ?_
    rw [turn_image]; rfl
  · change _ '' (_ ∪ _) = tutteSideTrace y (.inr (triangleOf y (m.Q (triangleFlag x q))))
    rw [image_union, conf_part, conf_part, turn_image]
    have hi : Fin.rev (if (triangleFlag x q).1.1 ∈ x.2 then (2 : Fin 3) else 0) = if (m.Q (triangleFlag x q)).1.1 ∈ y.2 then 2 else 0 := by
      by_cases h : (triangleFlag x q).1.1 ∈ x.2
      · rw [ite_eq_left h, ite_eq_right fun h' => (m.occ _).1 h' h]; rfl
      · rw [ite_eq_right h, ite_eq_left ((m.occ _).2 h)]; rfl
    rw [hi]
    unfold tutteSideTrace
    dsimp only
    rw [mir_flag, mir_seam]

/-- The mirror image of an embedded disk. -/
def mir (T : EmbeddedDisk x) : EmbeddedDisk y := ⟨T.filling, fun a => mirSide m (T.dart a), m.Q T.anchor, !T.blue⟩

theorem mir_point (T : EmbeddedDisk x) : m.conf T.point = (mir m T).point := by
  refine (m.conf_apply _ _).trans ?_
  rw [turn_corner]
  change _ = flagInclusion y.1.val (m.Q T.anchor) (triangleCorner (if !T.blue then 0 else 2))
  cases T.blue <;> rfl

theorem mir_color (a : TutteSide x) : P70.sideColor y (mirSide m a) = !P70.sideColor x a := by
  rcases a with t | q
  · change (!(m.Q t).2) = _
    rw [m.bit]; rfl
  · change (!(triangleFlag y (triangleOf y (m.Q (triangleFlag x q)))).2) = _
    rw [mir_flag, m.bit]; rfl

theorem mir_geometry {T : EmbeddedDisk x} (h : DiskGeometry T) : DiskGeometry (mir m T) where
  injective a b hab := h.injective (mir_inj m hab)
  flip a := by
    exact (congrArg (mirSide m) (h.flip a)).trans (mir_flip m _)
  next a ha := by
    exact (congrArg (mirSide m) (h.next a ha)).trans (mir_next m _)
  crossed a := by
    refine (h.crossed a).trans ?_
    change _ ↔ ∃ t, mirSide m (T.dart a) = _
    constructor
    · rintro ⟨t, ht⟩; exact ⟨m.Q t, by rw [ht]; rfl⟩
    · rintro ⟨t, ht⟩
      cases hd : T.dart a with
      | inl t => exact ⟨t, rfl⟩
      | inr q => rw [hd] at ht; cases ht
  turn a := by
    change sideOrigin y (mirSide m (T.dart (diskNext T.filling.2 (diskFlip T.filling.2 a)))) = sideOrigin y (mirSide m (T.dart a))
    rw [← mir_origin, ← mir_origin]; exact congrArg m.conf (h.turn a)
  colour i a hi := by
    obtain ⟨q, hq, hc⟩ := h.colour i a hi
    refine ⟨triangleOf y (m.Q (triangleFlag x q)), ?_, ?_⟩
    · change mirSide m (T.dart a) = _
      rw [hq]; rfl
    · rw [mir_flag, m.bit, hc]; rfl

theorem mir_flags {T : EmbeddedDisk x} (h : DiskGeometry T) (t : ST1.Flag n) : m.Q t ∈ (mir m T).flags ↔ t ∈ T.flags := by
  rw [(P1487.good h).flags_iff, (P1487.good (mir_geometry m h)).flags_iff]
  constructor
  · rintro ⟨a, ha⟩; exact ⟨a, mir_inj m ha⟩
  · rintro ⟨a, ha⟩; exact ⟨a, by change mirSide m (T.dart a) = _; rw [ha]; rfl⟩

theorem conf_range (t : ST1.Flag n) : m.conf '' range (flagInclusion x.1.val t) = range (flagInclusion y.1.val (m.Q t)) := by
  rw [← image_univ, conf_part, image_univ, show range turn = univ from turnHomeo.surjective.range_eq, image_univ]

theorem mir_cell {T : EmbeddedDisk x} (h : DiskGeometry T) : m.conf '' T.cell = (mir m T).cell := by
  unfold EmbeddedDisk.cell EmbeddedDisk.edgeSkeleton
  rw [image_union, image_union, image_iUnion₂, image_iUnion]
  congr 1
  · congr 1
    · ext z
      simp only [mem_iUnion]
      constructor
      · rintro ⟨t, ht, hz⟩; exact ⟨m.Q t, (mir_flags m h t).2 ht, by rwa [conf_range] at hz⟩
      · rintro ⟨t, ht, hz⟩
        obtain ⟨t, rfl⟩ := m.Q.surjective t
        exact ⟨t, (mir_flags m h t).1 ht, by rwa [conf_range]⟩
    · exact iUnion_congr fun a => mir_trace m _
  · ext z; constructor
    · rintro ⟨_, ⟨h0, rfl⟩, rfl⟩; exact ⟨h0, mir_point m T⟩
    · rintro ⟨h0, hz⟩; exact ⟨_, ⟨h0, rfl⟩, (mir_point m T).trans hz.symm⟩

theorem mir_slot (T : EmbeddedDisk x) (i : ℕ) : m.conf '' T.slotTrace i = (mir m T).slotTrace i := by
  rcases Nat.eq_zero_or_pos T.filling.1 with h0 | h0
  · rw [P1487.point_tip h0, P1487.point_tip (E := mir m T) h0, image_singleton, mir_point]
  · obtain ⟨a, ha⟩ := bd_exists T.filling.2 h0 i
    rw [P1487.slotTrace_some ha, P1487.slotTrace_some (E := mir m T) ha, mir_trace]; rfl

/-- Mirror images are parts of the mirror image. -/
theorem _root_.CriticalFK.P2009.Rel.mir {k : ℕ+} {M : Decorated k} {F : S08.Filling} {u : DiskDart F.2 → TutteSide M} {v : DiskDart F.2 → TutteSide x}
    {T : EmbeddedDisk M} {T' : EmbeddedDisk x} (h : Rel u v true T T') : Rel u (fun a => mirSide m (v a)) false T (mir m T') := by
  obtain ⟨⟨P, h1, h2, h3⟩, h4⟩ := h
  refine ⟨⟨P, h1, ?_, fun hz => ?_⟩, ?_⟩
  · unfold Fit P2009.mir; rw [h2]
  · obtain ⟨a, e1, e2⟩ := h3 hz
    exact ⟨a, e1, by rw [← mir_point, e2, mir_origin]⟩
  · change (!T'.blue) = _
    rw [h4]; cases T.blue <;> rfl

end CriticalFK.P2009
#print axioms CriticalFK.P2009.Rel.mir
#print axioms CriticalFK.P2009.mir_cell
