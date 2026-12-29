import CriticalFK.P2046Scene
import CriticalFK.P1351
import CriticalFK.P2000Link
import CriticalFK.P1999Twin

/-! P2139: two explorations which are related by `P659.Across` have related ring panels, so `Mate` and `Glued` are the same on both sides. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2139
open I01 S03 S08 S48 P656 P659 P2046

section tri
variable {n : ℕ+} {M : ST1.Decorated n}

theorem mem_sides {D : EmbeddedDisk M} {s : TutteSide M} : s ∈ D.sides ↔ ∃ a, D.dart a = s := by
  constructor
  · intro h; obtain ⟨a, -, h⟩ := List.mem_map.1 h; exact ⟨a, h⟩
  · rintro ⟨a, rfl⟩; exact side_mem D a

theorem next_flag {D : EmbeddedDisk M} (h : Located D) {a t} (ha : D.dart a = .inl t) :
    D.dart (diskNext D.filling.2 a) = tutteNext M (.inl t) := by
  rw [← ha]
  exact h.next a fun hh => hh.uncrossed ((h.cross a).2 ⟨t, ha⟩)

/-- Two flags of one disk lie in the same triangle: read from the filling. -/
theorem tri_darts {D : EmbeddedDisk M} (h : Located D) (hi : Function.Injective D.dart) {a b t u} (ha : D.dart a = .inl t) (hb : D.dart b = .inl u) :
    triangleOf M t = triangleOf M u ↔ b = a ∨ b = diskNext D.filling.2 a ∨ a = diskNext D.filling.2 b := by
  have h1 := next_flag h ha
  have h2 := next_flag h hb
  have key : ∀ t u, tutteNext M (.inl t) = .inl u → u = seam M t := by
    intro t u hh
    rcases P84.next_cases M t with ⟨c1, -⟩ | ⟨c1, -⟩
    · exact Sum.inl.inj (hh.symm.trans c1)
    · rw [c1] at hh; cases hh
  constructor
  · intro ht
    rcases (P70.triangleOf_eq_iff M t u).1 ht with rfl | rfl
    · exact .inl (hi (hb.trans ha.symm))
    · rcases P84.next_cases M t with ⟨c1, -⟩ | ⟨c1, c2⟩
      · exact .inr (.inl (hi (hb.trans (h1.trans c1).symm)))
      · rcases P84.next_cases M (seam M t) with ⟨d1, -⟩ | ⟨-, d2⟩
        · rw [P70.seam_involutive] at d1
          exact .inr (.inr (hi (ha.trans (h2.trans d1).symm)))
        · rw [P70.triangleOf_seam, c2, P70.seam_involutive] at d2
          exact .inl (hi (by rw [hb, ha, d2]))
  · rintro (rfl | rfl | rfl)
    · rw [ha] at hb; rw [Sum.inl.inj hb]
    · rw [key t u (h1.symm.trans hb), P70.triangleOf_seam]
    · rw [key u t (h2.symm.trans ha), P70.triangleOf_seam]
end tri

variable {k l : ℕ} {x : FiniteSample k} {y : FiniteSample l}

/-- The relation of the darts is one to one and respects flags and triangles. -/
structure Fair (S : Across x y) : Prop where
  uniq : ∀ {s t t'}, S.rel s t → S.rel s t' → t = t'
  uniq' : ∀ {s s' t}, S.rel s t → S.rel s' t → s = s'
  cross : ∀ {s t}, S.rel s t → ((∃ u, s = .inl u) ↔ ∃ u, t = .inl u)
  tri : ∀ {t t' u u'}, S.rel (.inl t) (.inl t') → S.rel (.inl u) (.inl u') →
    (triangleOf (ST1.representative x.1.1) t = triangleOf (ST1.representative x.1.1) u ↔
      triangleOf (ST1.representative y.1.1) t' = triangleOf (ST1.representative y.1.1) u')

/-- The cap of a disk. -/
theorem fair_cap {D : EmbeddedDisk (ST1.representative x.1.1)} (A : SideData D) {u : Seeds}
    (hu : ∀ q v, localKeys A.loopsMap A.births q = some v → u q = x.2 v) : Fair (A.across u hu) where
  uniq := by
    rintro s t t' ⟨a, h1, h2⟩ ⟨b, h3, h4⟩
    rw [← h2, ← h4, A.injective (h1.trans h3.symm)]
  uniq' := by
    rintro s s' t ⟨a, h1, h2⟩ ⟨b, h3, h4⟩
    rw [← h1, ← h3, P1118.joined_injective A.cap (h2.trans h4.symm)]
  cross := fun h => A.relation_cross h
  tri := by
    rintro t t' u u' ⟨a, h1, h2⟩ ⟨b, h3, h4⟩
    exact (tri_darts A.located A.injective h1 h3).trans
      (tri_darts (D := A.cap.interior) (cap_located A.exact) (P1118.joined_injective A.cap) h2 h4).symm

variable {S : Across x y} {tw : Bool}

theorem rel_left {C : EmbeddedDisk (ST1.representative x.1.1)} {C' : EmbeddedDisk (ST1.representative y.1.1)} (h : DiskRel S.rel C C') {s}
    (hs : s ∈ C.sides) : ∃ s', s' ∈ C'.sides ∧ S.rel s s' := by
  obtain ⟨a, rfl⟩ := mem_sides.1 hs
  exact ⟨_, mem_sides.2 ⟨_, rfl⟩, h.choose_spec a⟩

theorem rel_right {C : EmbeddedDisk (ST1.representative x.1.1)} {C' : EmbeddedDisk (ST1.representative y.1.1)} (h : DiskRel S.rel C C') {s'}
    (hs : s' ∈ C'.sides) : ∃ s, s ∈ C.sides ∧ S.rel s s' := by
  obtain ⟨a, rfl⟩ := mem_sides.1 hs
  exact ⟨_, mem_sides.2 ⟨_, rfl⟩, h.symm.choose_spec a⟩

theorem Fair.sides (F : Fair S) {C : EmbeddedDisk (ST1.representative x.1.1)} {C' : EmbeddedDisk (ST1.representative y.1.1)}
    (h : DiskRel S.rel C C') {s s'} (hs : S.rel s s') : s ∈ C.sides ↔ s' ∈ C'.sides := by
  constructor
  · intro h1; obtain ⟨t, h2, h3⟩ := rel_left h h1; rwa [F.uniq hs h3]
  · intro h1; obtain ⟨t, h2, h3⟩ := rel_right h h1; rwa [F.uniq' hs h3]

/-- Related panels. -/
def PanelRel (S : Across x y) (P : RingPanel (ST1.representative x.1.1)) (P' : RingPanel (ST1.representative y.1.1)) : Prop :=
  ∃ h : P.length = P'.length, ∀ i : Fin P.length,
    ((∀ u, P.flag i = some u → ∃ u', P'.flag (i.cast h) = some u' ∧ S.rel (.inl u) (.inl u')) ∧
      ∀ u', P'.flag (i.cast h) = some u' → ∃ u, P.flag i = some u ∧ S.rel (.inl u) (.inl u')) ∧
    P'.label (i.cast h) = (P.label i).map S.names ∧ P'.outerBase (i.cast h) = P.outerBase i

/-- The identification of a face step. -/
theorem face_ident {z : PeelState (ST1.representative x.1.1)} {a : PeelEvent (ST1.representative x.1.1)} {s runs}
    (hs : a.step = .face s runs) (ha : IsPeelEvent x z a) : ∃ e, FacePanelIdentification x z s runs a.child a.after.disk e := by
  obtain ⟨-, -, -, -, h⟩ := ha
  cases hi : a.instruction with
  | bridge => rw [hs, hi] at h; exact h.elim
  | face s' d r c =>
    rw [hs, hi] at h
    obtain ⟨-, -, ⟨-, -, -, e, h1, h2, h3, -⟩, -⟩ := h
    exact ⟨e, h1, h2, h3⟩

theorem crossed_iff {n : ℕ+} {M : ST1.Decorated n} {d : TutteSide M} {u} : crossedFlag d = some u ↔ d = .inl u := by
  cases d <;> simp [crossedFlag]

/-- **The panels of related steps.** -/
theorem panel_rel (F : Fair S) {z : PeelState (ST1.representative x.1.1)} {z' : PeelState (ST1.representative y.1.1)}
    {a : PeelEvent (ST1.representative x.1.1)} {a' : PeelEvent (ST1.representative y.1.1)} (hz : StateRel S z z')
    (ha : IsPeelEvent x z a) (ha' : IsPeelEvent y z' a') (he : EventRel S tw a a') :
    PanelRel S (facePanel x z a) (facePanel y z' a') := by
  have hv := ha.1
  have hv' := ha'.1
  obtain ⟨hs, hc0, hr0, -, -⟩ := he
  have hc := hc0.choose
  have hr := hr0.1.choose
  clear hc0 hr0
  cases hst : a.step with
  | bridge s j =>
    unfold facePanel
    rw [← hs, hst]
    exact ⟨rfl, fun i => Fin.elim0 i⟩
  | face s runs =>
    have hx := face_ident hst ha
    have hx' := face_ident (hs.symm.trans hst) ha'
    clear ha ha'
    rcases a with ⟨st, ins, ⟨E, f, t, b⟩, ⟨⟨G, g, t₂, b₂⟩, fr⟩⟩
    rcases a' with ⟨st', ins', ⟨E', f', t', b'⟩, ⟨⟨G', g', t₂', b₂'⟩, fr'⟩⟩
    dsimp only at hc hr hs hst hx hx'
    subst hs hst hc hr
    have key := fun u => P2000.models_match hz hv hv' hx.choose_spec.1 hx'.choose_spec.1 u
    unfold facePanel
    dsimp only
    rw [dite_eq_left hx, dite_eq_left hx']
    refine ⟨rfl, fun i => ⟨⟨fun u hu => ?_, fun u hu => ?_⟩, ?_, rfl⟩⟩
    · have hu := crossed_iff.1 hu
      have h1 := key (.inr (i, (runWord s runs)[i]))
      rw [hu] at h1
      obtain ⟨u', hu'⟩ := (F.cross h1).1 ⟨u, rfl⟩
      rw [hu'] at h1
      exact ⟨u', crossed_iff.2 hu', h1⟩
    · have hu := crossed_iff.1 hu
      have h1 := key (.inr (i, (runWord s runs)[i]))
      rw [show z'.disk.dart (hx'.choose (.inr (i, (runWord s runs)[i]))) = .inl u from hu] at h1
      obtain ⟨u', hu'⟩ := (F.cross h1).2 ⟨u, rfl⟩
      rw [hu'] at h1
      exact ⟨u', crossed_iff.2 hu', h1⟩
    · change Option.map _ (faceBase E.2 G.2 (runWord s runs) i) = Option.map _ (Option.map _ (faceBase E.2 G.2 (runWord s runs) i))
      rw [Option.map_map]
      exact congrArg (fun q => Option.map q _) (funext fun b => S.number _ _ (key b))

/-- `P2046.Mate`, for any panel and disk. -/
def MateOf {n : ℕ+} {M : ST1.Decorated n} (P : RingPanel M) (C : EmbeddedDisk M) (s s' : TutteSide M) : Prop :=
  s' ∈ C.sides ∧ ∃ (i i' : Fin P.length) (t u : _), s = .inl t ∧ P.flag i = some u ∧ triangleOf M t = triangleOf M u ∧
    P.outerBase i' = false ∧ P.label i' = some (sideNumber s') ∧ ∀ l, (i ≤ l ∧ l < i') ∨ (i' < l ∧ l ≤ i) → P.outerBase l = true

theorem mateOf_iff (F : Fair S) {P : RingPanel (ST1.representative x.1.1)} {P' : RingPanel (ST1.representative y.1.1)}
    (hP : PanelRel S P P') {C C'} (hC : DiskRel S.rel C C') {s s' r r'} (hs : S.rel s s') (hr : S.rel r r') :
    MateOf P C s r ↔ MateOf P' C' s' r' := by
  rcases P with ⟨N, o, b, fl, la, ou⟩
  rcases P' with ⟨N', o', b', fl', la', ou'⟩
  obtain ⟨h, hP⟩ := hP
  dsimp only at h
  subst h
  simp only [Fin.cast_eq_self] at hP
  have ho : ou' = ou := funext fun i => (hP i).2.2
  subst ho
  have hl : ∀ i, la i = some (sideNumber r) ↔ la' i = some (sideNumber r') := by
    intro i
    rw [(hP i).2.1, S.number _ _ hr]
    cases la i <;> simp
  unfold MateOf
  dsimp only
  refine and_congr (F.sides hC hr) (exists_congr fun i => exists_congr fun i' => ?_)
  constructor
  · rintro ⟨t, u, rfl, h1, h2, h3, h4, h5⟩
    obtain ⟨t', rfl⟩ := (F.cross hs).1 ⟨t, rfl⟩
    obtain ⟨u', h6, h7⟩ := (hP i).1.1 u h1
    exact ⟨t', u', rfl, h6, (F.tri hs h7).1 h2, h3, (hl i').1 h4, h5⟩
  · rintro ⟨t', u', rfl, h1, h2, h3, h4, h5⟩
    obtain ⟨t, rfl⟩ := (F.cross hs).2 ⟨t', rfl⟩
    obtain ⟨u, h6, h7⟩ := (hP i).1.2 u' h1
    exact ⟨t, u, rfl, h6, (F.tri hs h7).2 h2, h3, (hl i').2 h4, h5⟩

theorem glued_iff (F : Fair S) {z : PeelState (ST1.representative x.1.1)} {z' : PeelState (ST1.representative y.1.1)}
    {a : PeelEvent (ST1.representative x.1.1)} {a' : PeelEvent (ST1.representative y.1.1)} (hz : StateRel S z z')
    (he : EventRel S tw a a') {s s'} (hs : S.rel s s') : Glued x z a s ↔ Glued y z' a' s' := by
  have hc : crossedFlag s = none ↔ crossedFlag s' = none := by
    have := F.cross hs
    cases s <;> cases s' <;> simp_all [crossedFlag]
  unfold Glued
  rw [F.sides he.2.1 hs, F.sides he.2.2.1.1 hs, F.sides hz.1 hs, hc]

end CriticalFK.P2139
