import CriticalFK.P1487Step
import CriticalFK.P1742Corner

/-! P1492: two embedded disks with the same filling: their darts correspond, with colours, triangles and edges.
`Rel` collects what is asked of a correspondence of sides which is closed under turning in inner triangles. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1492
open I01 S03 ST1 P490 P506 P1487

variable {n n' : ℕ+} {M : ST1.Decorated n} {M' : ST1.Decorated n'}

/-- Equal orientation bit, equal state of the edge. -/
def Sim (M : ST1.Decorated n) (M' : ST1.Decorated n') (t : Flag n) (t' : Flag n') : Prop :=
  t.2 = t'.2 ∧ (P84.Occ M t ↔ P84.Occ M' t')

/-- The base of the triangle of a flag. -/
abbrev bs (M : ST1.Decorated n) (t : Flag n) : TutteSide M := .inr (triangleOf M t)

/-- Slot `i` as a side of the map. -/
def sd (T : EmbeddedDisk M) (i : ℕ) : Option (TutteSide M) := (boundaryDart T.filling.2 i).map T.dart

/-- Corresponding darts of two embeddings of one filling. -/
def RC (C : EmbeddedDisk M) (C' : EmbeddedDisk M') (s : TutteSide M) (s' : TutteSide M') : Prop :=
  ∃ (h : C.filling = C'.filling) (a : DiskDart C.filling.2), s = C.dart a ∧ s' = C'.dart (h ▸ a)

/-- A related pair of flags which share the same triangle data: seam and base are related too. -/
def TriOf (R : TutteSide M → TutteSide M' → Prop) (s : TutteSide M) (s' : TutteSide M') : Prop :=
  ∃ t t', bs M t = s ∧ bs M' t' = s' ∧ R (.inl t) (.inl t')

theorem sim_of {t : Flag n} {t' : Flag n'} (hb : t.2 = t'.2)
    (hn : (∃ u, tutteNext M (.inl t) = .inl u) ↔ ∃ u, tutteNext M' (.inl t') = .inl u) : Sim M M' t t' := by
  refine ⟨hb, ?_⟩
  have key : ∀ {n : ℕ+} (M : ST1.Decorated n) (t : Flag n), (∃ u, tutteNext M (.inl t) = .inl u) ↔ t.2 = decide (¬ P84.Occ M t) := by
    intro n M t
    change (∃ u, (if t.2 = decide (t.1.1 ∉ M.2) then Sum.inl (seam M t) else Sum.inr (triangleOf M t) : TutteSide M) = .inl u) ↔ _
    by_cases h : t.2 = decide (t.1.1 ∉ M.2)
    · rw [ite_eq_left h]; exact ⟨fun _ => h, fun _ => ⟨_, rfl⟩⟩
    · rw [ite_eq_right h]; exact ⟨fun ⟨_, h⟩ => (nomatch h), fun h' => (h h').elim⟩
  rw [key, key, ← hb] at hn
  by_cases h1 : P84.Occ M t <;> by_cases h2 : P84.Occ M' t' <;> cases hc : t.2 <;> simp_all

theorem color_slot {D : EmbeddedDisk M} (hD : DiskGeometry D) {a} (h : Slot D.filling.2 a) :
    P70.sideColor M (D.dart a) = D.blue := by
  obtain ⟨i, hi⟩ := h
  obtain ⟨q, hq, hc⟩ := hD.colour i a hi
  rw [hq]
  change (!(triangleFlag M q).2) = _
  rw [hc, Bool.not_not]

theorem cross_color {D : EmbeddedDisk M} (hD : DiskGeometry D) (a) :
    diskCrossed D.filling.2 a ↔ P70.sideColor M (D.dart a) ≠ P70.sideColor M (D.dart (diskFlip D.filling.2 a)) := by
  rw [hD.crossed, hD.flip, P70.sideColor_flip]

theorem ff {p : ℕ} (D : Disk p) (a : DiskDart D) : diskFlip D (diskFlip D a) = a := P1328.diskFlip_flip D a

section Same
variable {F : S08.Filling} {f : DiskDart F.2 → TutteSide M} {f' : DiskDart F.2 → TutteSide M'}
  {c : Flag n} {c' : Flag n'} {b : Bool}

/-- Equal fillings with equal colour of the rim: equal colours everywhere. -/
theorem same_color (h : DiskGeometry (⟨F, f, c, b⟩ : EmbeddedDisk M)) (h' : DiskGeometry (⟨F, f', c', b⟩ : EmbeddedDisk M'))
    (a : DiskDart F.2) : P70.sideColor M (f a) = P70.sideColor M' (f' a) := by
  have hfl : ∀ a, P70.sideColor M (f a) = P70.sideColor M' (f' a) →
      P70.sideColor M (f (diskFlip F.2 a)) = P70.sideColor M' (f' (diskFlip F.2 a)) := by
    intro a ha
    have h1 := cross_color h a
    have h2 := cross_color h' a
    dsimp only at h1 h2
    rw [h1, ← ha] at h2
    revert h2
    generalize P70.sideColor M (f a) = x
    generalize P70.sideColor M (f (diskFlip F.2 a)) = y
    generalize P70.sideColor M' (f' (diskFlip F.2 a)) = z
    cases x <;> cases y <;> cases z <;> simp
  refine connected F.2 (S := fun a => P70.sideColor M (f a) = P70.sideColor M' (f' a)) (fun a ha => ?_) (fun a ha => ?_) hfl a
  · exact (color_slot h ⟨0, ha⟩).trans (color_slot h' ⟨0, ha⟩).symm
  · have h1 := P1742.color_of_origin M (h.turn (diskFlip F.2 a))
    have h2 := P1742.color_of_origin M' (h'.turn (diskFlip F.2 a))
    dsimp only at h1 h2
    rw [ff] at h1 h2
    rw [h1, h2]; exact hfl a ha

/-- Crossed darts of the same filling are corresponding flags. -/
theorem same_flag (h : DiskGeometry (⟨F, f, c, b⟩ : EmbeddedDisk M)) (h' : DiskGeometry (⟨F, f', c', b⟩ : EmbeddedDisk M'))
    {a : DiskDart F.2} {t t'} (ha : f a = .inl t) (ha' : f' a = .inl t') :
    Sim M M' t t' ∧ (∃ a', f a' = .inl (seam M t) ∧ f' a' = .inl (seam M' t')) ∧
      ∃ a', f a' = bs M t ∧ f' a' = bs M' t' := by
  have hc : diskCrossed F.2 a := (h.crossed a).2 ⟨t, ha⟩
  have hs : ¬ Slot F.2 a := fun hs => hs.uncrossed hc
  have hs1 : ¬ Slot F.2 (diskNext F.2 a) := fun h => hs (slot_of_next h)
  have h1 : f (diskNext F.2 a) = tutteNext M (.inl t) := ha ▸ h.next a ((P1284.not_slot_iff a).1 hs)
  have h1' : f' (diskNext F.2 a) = tutteNext M' (.inl t') := ha' ▸ h'.next a ((P1284.not_slot_iff a).1 hs)
  have h2 : f (diskNext F.2 (diskNext F.2 a)) = tutteNext M (f (diskNext F.2 a)) := h.next _ ((P1284.not_slot_iff _).1 hs1)
  have h2' : f' (diskNext F.2 (diskNext F.2 a)) = tutteNext M' (f' (diskNext F.2 a)) := h'.next _ ((P1284.not_slot_iff _).1 hs1)
  have e1 := h.crossed (diskNext F.2 a)
  have e1' := h'.crossed (diskNext F.2 a)
  dsimp only at e1 e1'
  rw [h1] at e1 h2
  rw [h1'] at e1' h2'
  refine ⟨sim_of ?_ (e1.symm.trans e1'), ?_⟩
  · have := same_color h h' a
    rw [ha, ha'] at this
    simpa [P70.sideColor] using this
  · rcases P84.next_cases M t with ⟨g1, g2⟩ | ⟨g1, g2⟩ <;> rcases P84.next_cases M' t' with ⟨g1', g2'⟩ | ⟨g1', g2'⟩
    · exact ⟨⟨_, h1.trans g1, h1'.trans g1'⟩, _, h2.trans (g1 ▸ g2), h2'.trans (g1' ▸ g2')⟩
    · have := e1'.1 (e1.2 ⟨_, g1⟩); rw [g1'] at this; obtain ⟨_, h⟩ := this; cases h
    · have := e1.1 (e1'.2 ⟨_, g1'⟩); rw [g1] at this; obtain ⟨_, h⟩ := this; cases h
    · exact ⟨⟨_, h2.trans (g1 ▸ g2), h2'.trans (g1' ▸ g2')⟩, _, h1.trans g1, h1'.trans g1'⟩

/-- An inner uncrossed dart is the base of corresponding triangles. -/
theorem same_base (h : DiskGeometry (⟨F, f, c, b⟩ : EmbeddedDisk M)) (h' : DiskGeometry (⟨F, f', c', b⟩ : EmbeddedDisk M'))
    {a : DiskDart F.2} (hs : ¬ Slot F.2 a) (hc : ¬ diskCrossed F.2 a) :
    ∃ a₁ t t', f a₁ = .inl t ∧ f' a₁ = .inl t' ∧ bs M t = f a ∧ bs M' t' = f' a := by
  have key : ∀ {n : ℕ+} {M : ST1.Decorated n} {f : DiskDart F.2 → TutteSide M} {c : Flag n},
      DiskGeometry (⟨F, f, c, b⟩ : EmbeddedDisk M) → ∃ t, f (diskNext F.2 a) = .inl t ∧ bs M t = f a := by
    intro n M f c h
    have h1 := h.next a ((P1284.not_slot_iff a).1 hs)
    dsimp only at h1
    cases ha : f a with
    | inl t => exact absurd ((h.crossed a).2 ⟨t, ha⟩) hc
    | inr q =>
      refine ⟨triangleFlag M q, h1.trans (by rw [ha]; rfl), ?_⟩
      exact congrArg Sum.inr (P70.triangleOf_triangleFlag M q)
  obtain ⟨t, h1, h2⟩ := key h
  obtain ⟨t', h1', h2'⟩ := key h'
  exact ⟨_, t, t', h1, h1', h2, h2'⟩

end Same

/-! ### The same, for the relation `RC` -/

section RCs
variable {C : EmbeddedDisk M} {C' : EmbeddedDisk M'}

theorem RC.right {s s₁ s₂} (hC : DiskGeometry C) (h1 : RC C C' s s₁) (h2 : RC C C' s s₂) : s₁ = s₂ := by
  obtain ⟨h, a, rfl, rfl⟩ := h1
  obtain ⟨_, b, hb, rfl⟩ := h2
  rw [hC.injective hb]

theorem RC.left (h' : DiskGeometry C') {s s₁ s₂} (h1 : RC C C' s₁ s) (h2 : RC C C' s₂ s) : s₁ = s₂ := by
  rcases C with ⟨F, f, c, b⟩
  rcases C' with ⟨F', f', c', b'⟩
  obtain ⟨h, a, rfl, rfl⟩ := h1
  obtain ⟨_, b, rfl, hb⟩ := h2
  dsimp only at h
  subst h
  exact congrArg f (h'.injective hb)

theorem RC.flip (hC : DiskGeometry C) (h' : DiskGeometry C') {s s'} (h1 : RC C C' s s') :
    RC C C' (tutteFlip M s) (tutteFlip M' s') := by
  rcases C with ⟨F, f, c, b⟩
  rcases C' with ⟨F', f', c', b'⟩
  obtain ⟨h, a, rfl, rfl⟩ := h1
  dsimp only at h
  subst h
  exact ⟨rfl, diskFlip F.2 a, (hC.flip a).symm, (h'.flip a).symm⟩

theorem RC.flag (hC : DiskGeometry C) (h' : DiskGeometry C') (hb : C.blue = C'.blue) {t t'} (h1 : RC C C' (.inl t) (.inl t')) :
    Sim M M' t t' ∧ RC C C' (.inl (seam M t)) (.inl (seam M' t')) ∧ RC C C' (bs M t) (bs M' t') := by
  rcases C with ⟨F, f, c, b⟩
  rcases C' with ⟨F', f', c', b'⟩
  obtain ⟨h, a, h1, h2⟩ := h1
  dsimp only at h hb
  subst h; subst hb
  obtain ⟨e1, ⟨a₁, e2, e3⟩, a₂, e4, e5⟩ := same_flag hC h' h1.symm h2.symm
  exact ⟨e1, ⟨rfl, a₁, e2.symm, e3.symm⟩, rfl, a₂, e4.symm, e5.symm⟩

theorem RC.kind (hC : DiskGeometry C) (h' : DiskGeometry C') {s s'} (h1 : RC C C' s s') :
    (∃ t t', s = .inl t ∧ s' = .inl t') ∨ ∃ q q', s = .inr q ∧ s' = .inr q' := by
  rcases C with ⟨F, f, c, b⟩
  rcases C' with ⟨F', f', c', b'⟩
  obtain ⟨h, a, h1, h2⟩ := h1
  dsimp only at h
  subst h
  have e1 := hC.crossed a
  have e2 := h'.crossed a
  dsimp only at e1 e2 h1 h2
  rw [← h1] at e1
  rw [← h2] at e2
  rcases s with t | q <;> rcases s' with t' | q'
  · exact .inl ⟨t, t', rfl, rfl⟩
  · obtain ⟨_, h⟩ := e2.1 (e1.2 ⟨t, rfl⟩); cases h
  · obtain ⟨_, h⟩ := e1.1 (e2.2 ⟨t', rfl⟩); cases h
  · exact .inr ⟨q, q', rfl, rfl⟩

/-- A corresponding pair of bases bounds corresponding triangles, or it is a pair of slots. -/
theorem RC.base (hC : DiskGeometry C) (h' : DiskGeometry C') (hb : C.blue = C'.blue) {q q'} (h1 : RC C C' (.inr q) (.inr q')) :
    TriOf (RC C C') (.inr q) (.inr q') ∨ ∃ m < C.filling.1, sd C m = some (.inr q) ∧ sd C' m = some (.inr q') := by
  rcases C with ⟨F, f, c, b⟩
  rcases C' with ⟨F', f', c', b'⟩
  obtain ⟨h, a, h1, h2⟩ := h1
  dsimp only at h hb
  subst h; subst hb
  dsimp only at h1 h2
  by_cases hs : Slot F.2 a
  · obtain ⟨m, hm, ha⟩ := hs.lt
    exact .inr ⟨m, hm, by simp only [sd, ha, Option.map_some, h1], by simp only [sd, ha, Option.map_some, h2]⟩
  · have hc : ¬ diskCrossed F.2 a := fun hc => by
      obtain ⟨t, ht⟩ := (hC.crossed a).1 hc
      cases h1.trans ht
    obtain ⟨a₁, t, t', e1, e2, e3, e4⟩ := same_base hC h' hs hc
    exact .inl ⟨t, t', e3.trans h1.symm, e4.trans h2.symm, rfl, a₁, e1.symm, e2.symm⟩

theorem RC.slot (h : C.filling = C'.filling) {m : ℕ} (hm : m < C.filling.1) :
    ∃ s s', sd C m = some s ∧ sd C' m = some s' ∧ RC C C' s s' := by
  rcases C with ⟨F, f, c, b⟩
  rcases C' with ⟨F', f', c', b'⟩
  dsimp only at h
  subst h
  obtain ⟨a, ha⟩ := bd_exists F.2 (by dsimp only at hm; omega) m
  exact ⟨f a, f' a, by simp only [sd, ha, Option.map_some], by simp only [sd, ha, Option.map_some], rfl, a, rfl, rfl⟩

theorem RC.total (h : C.filling = C'.filling) (a : DiskDart C.filling.2) : ∃ s', RC C C' (C.dart a) s' := ⟨_, h, a, rfl, rfl⟩

theorem RC.total' (h : C.filling = C'.filling) (a : DiskDart C'.filling.2) : ∃ s, RC C C' s (C'.dart a) := by
  rcases C with ⟨F, f, c, b⟩
  rcases C' with ⟨F', f', c', b'⟩
  dsimp only at h
  subst h
  exact ⟨_, rfl, a, rfl, rfl⟩

theorem RC.mem {s s'} (h : RC C C' s s') : s ∈ range C.dart ∧ s' ∈ range C'.dart := by
  obtain ⟨_, a, rfl, rfl⟩ := h
  exact ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩

end RCs

end CriticalFK.P1492
