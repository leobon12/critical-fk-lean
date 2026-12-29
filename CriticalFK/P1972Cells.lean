import CriticalFK.P1972Rings

/-! P1972: corresponding pieces hold corresponding flags and own corresponding darts. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1972
open I01 S03 S08 S48 P656 P659
open P865 (centreOf)

variable {x y : PalmSample}

theorem good_of {n : ℕ+} {M : ST1.Decorated n} {D : EmbeddedDisk M} (h : Located D) : P874.Good D :=
  ⟨h.cross, fun a ha => h.next a fun hs => hs.uncrossed ha⟩

theorem centre_disk {D : Dk x} (h : Located D) {t} : centreOf x t ∈ D.cell ↔ (.inl t : TutteSide (Mp x)) ∈ range D.dart :=
  ⟨(good_of h).centre_iff, fun ⟨a, ha⟩ => (good_of h).range_subset ⟨a, ha⟩ ⟨P874.centre, rfl⟩⟩

theorem centre_slice {r : RingPanel (Mp x)} {lo hi : ℕ} {t} : centreOf x t ∈ r.slice lo hi ↔
    ∃ i u, lo ≤ r.baseIndex i ∧ r.baseIndex i < hi ∧ r.flag i = some u ∧ triangleOf (Mp x) t = triangleOf (Mp x) u := by
  constructor
  · intro h
    obtain ⟨t1, ⟨i, a1, a2, u, hu, htu⟩, w, hw⟩ := mem_iUnion₂.mp h
    obtain rfl := (P874.centre_flag hw.symm).2
    exact ⟨i, u, a1, a2, hu, htu⟩
  · rintro ⟨i, u, a1, a2, hu, htu⟩
    exact mem_iUnion₂.mpr ⟨t, ⟨i, a1, a2, u, hu, htu⟩, ⟨P874.centre, rfl⟩⟩

theorem seam_triangle (t : ST1.Flag (ST4.size x.1)) : triangleOf (Mp x) (seam (Mp x) t) = triangleOf (Mp x) t :=
  Quotient.sound (.symm _ _ (.rel _ _ rfl))

section one
variable (T : Twin x y)
include T

theorem Twin.tri {t u t' u'} (h : T.W.rel (.inl t) (.inl t')) (h' : T.W.rel (.inl u) (.inl u')) :
    triangleOf (Mp x) t = triangleOf (Mp x) u ↔ triangleOf (Mp y) t' = triangleOf (Mp y) u' := by
  constructor <;> intro he
  · rcases P874.triangle_flags he with rfl | rfl
    · rw [Sum.inl.inj (T.right h h')]
    · rw [Sum.inl.inj (T.right h' (T.seam h)), seam_triangle]
  · rcases P874.triangle_flags he with rfl | rfl
    · rw [Sum.inl.inj (T.left h h')]
    · rw [Sum.inl.inj (T.left h' (T.seam h)), seam_triangle]

theorem Twin.range {D : Dk x} {E : Dk y} (h : DiskRel T.W.rel D E) {s s'} (hs : T.W.rel s s') :
    s ∈ range D.dart ↔ s' ∈ range E.dart := by
  obtain ⟨F, d, t, b⟩ := D
  obtain ⟨F', e, u, c⟩ := E
  obtain ⟨h1, h2⟩ := h
  dsimp only at h1
  subst h1
  replace h2 : ∀ a, T.W.rel (d a) (e a) := h2
  constructor
  · rintro ⟨a, rfl⟩; exact ⟨a, T.right (h2 a) hs⟩
  · rintro ⟨a, rfl⟩; exact ⟨a, T.left (h2 a) hs⟩

omit T in
theorem range_dom {W : Across x.2.1 y.2.1} {D : Dk x} {E : Dk y} (h : DiskRel W.rel D E) :
    (∀ s ∈ range D.dart, ∃ s', W.rel s s') ∧ ∀ s' ∈ range E.dart, ∃ s, W.rel s s' := by
  obtain ⟨F, d, t, b⟩ := D
  obtain ⟨F', e, u, c⟩ := E
  obtain ⟨h1, h2⟩ := h
  dsimp only at h1
  subst h1
  replace h2 : ∀ a, W.rel (d a) (e a) := h2
  exact ⟨by rintro _ ⟨a, rfl⟩; exact ⟨_, h2 a⟩, by rintro _ ⟨a, rfl⟩; exact ⟨_, h2 a⟩⟩

theorem Twin.slice {r : RingPanel (Mp x)} {r' : RingPanel (Mp y)} (h : RingR T.W r r') {t t'} (ht : T.W.rel (.inl t) (.inl t'))
    (lo hi : ℕ) : centreOf x t ∈ r.slice lo hi ↔ centreOf y t' ∈ r'.slice lo hi := by
  rw [centre_slice, centre_slice]
  constructor
  · rintro ⟨i, u, a1, a2, a3, a4⟩
    let i' : Fin r'.length := ⟨i.val, by rw [h.len]; exact i.2⟩
    obtain ⟨u1, v, b1, b2, b3⟩ := h.flag i i' rfl
    obtain rfl := Option.some.inj (a3.symm.trans b1)
    exact ⟨i', v, by rw [h.base i i' rfl]; exact a1, by rw [h.base i i' rfl]; exact a2, b2, (T.tri ht b3).1 a4⟩
  · rintro ⟨i', u, a1, a2, a3, a4⟩
    let i : Fin r.length := ⟨i'.val, by rw [← h.len]; exact i'.2⟩
    obtain ⟨u1, v, b1, b2, b3⟩ := h.flag i i' rfl
    obtain rfl := Option.some.inj (a3.symm.trans b2)
    exact ⟨i, u1, by rw [← h.base i i' rfl]; exact a1, by rw [← h.base i i' rfl]; exact a2, b1, (T.tri ht b3).2 a4⟩

theorem Twin.disk {D : Dk x} {E : Dk y} (h : DiskRel T.W.rel D E) (hD : Located D) (hE : Located E) {t t'}
    (ht : T.W.rel (.inl t) (.inl t')) : centreOf x t ∈ D.cell ↔ centreOf y t' ∈ E.cell := by
  rw [centre_disk hD, centre_disk hE]; exact T.range h ht

theorem Twin.exposed {z : PeelState (Mp x)} {w : PeelState (Mp y)} {e : PeelEvent (Mp x)} {f : PeelEvent (Mp y)}
    (hz : StR T.W z w) (he : IsPeelEvent x.2.1 z e) (hf : IsPeelEvent y.2.1 w f) (h : EvR T.W e f) {t t'}
    (ht : T.W.rel (.inl t) (.inl t')) :
    centreOf x t ∈ exposedOperation x.2.1 z e ↔ centreOf y t' ∈ exposedOperation y.2.1 w f := by
  have hr := face_rings T hz he hf h
  unfold exposedOperation
  rw [h.step]
  cases e.step with
  | bridge => exact iff_of_false (fun h => P874.edge_centre h) (fun h => P874.edge_centre h)
  | face =>
    dsimp only
    rw [mem_union, mem_union, T.slice hr ht, hr.outer]
    exact or_congr_right (iff_of_false (fun h => P874.edge_centre h) (fun h => P874.edge_centre h))

/-- The panel of a piece which is not central. -/
theorem Twin.panel {p : MosaicPiece x} {p' : MosaicPiece y} (h : PcR T.W p p') (hc : ∀ t u, p.request ≠ .central t u) :
    RingR T.W p.panel p'.panel := by
  obtain ⟨r, a, b, z, w, l, i, j⟩ := p
  obtain ⟨r', a', b', z', w', l', i', j'⟩ := p'
  obtain ⟨h1, -, -, -, -, h2, -, h3, h4⟩ := h
  dsimp only at h1 h2 h3 hc
  subst h1
  have key : ∀ {v : PalmSample} (q : MosaicPiece v), (∀ t u, q.request ≠ .central t u) → q.panel = match q.before, q.events.head? with
      | some z, some e => facePanel v.2.1 z e
      | _, _ => emptyPanel _ := by
    rintro v ⟨r, a, b, z, w, l, i, j⟩ hc
    cases r <;> first | rfl | exact absurd rfl (hc _ _)
  rw [key _ hc, key _ hc]
  dsimp only
  cases h3 with
  | nil => cases h2 <;> exact .empty _
  | @cons e f l l' h3 h5 =>
    obtain ⟨z1, w1, f1, g1, g2, g3, g4, g5, g6, g7⟩ := h4 0 e rfl
    obtain rfl : z = some z1 := g1
    obtain rfl : z' = some w1 := g2
    obtain rfl : f = f1 := Option.some.inj g3
    exact face_rings T g4 g5 g6 g7

omit T in
theorem mem_sweep {v : PalmSample} {p : MosaicPiece v} {a s u} (hr : p.request = .sweep a s u) {o} : o ∈ p.cell ↔
    ∃ i e, p.events[i]? = some e ∧ (o ∈ e.child.cell ∨ ∃ z, p.eventBefore i = some z ∧ o ∈ exposedOperation v.2.1 z e) := by
  obtain ⟨r, f, l, z, w, ev, i, j⟩ := p
  dsimp only at hr
  subst hr
  change o ∈ ⋃ _, _ ↔ _
  rw [mem_iUnion]
  constructor
  · rintro ⟨i, h | h⟩
    · exact ⟨i, _, List.getElem?_eq_getElem i.2, .inl h⟩
    · refine ⟨i, _, List.getElem?_eq_getElem i.2, .inr ?_⟩
      generalize MosaicPiece.eventBefore _ _ = q at h ⊢
      cases q with
      | none => exact h.elim
      | some z => exact ⟨z, rfl, h⟩
  · rintro ⟨i, e, h1, h2⟩
    obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 h1
    refine ⟨⟨i, hi⟩, h2.imp id ?_⟩
    rintro ⟨z, h3, h4⟩
    rw [h3]; exact h4

/-- **Corresponding flags lie in corresponding pieces.** -/
theorem Twin.cell {p : MosaicPiece x} {p' : MosaicPiece y} (h : PcR T.W p p') (hc : ∀ t u, p.request ≠ .central t u) {t t'}
    (ht : T.W.rel (.inl t) (.inl t')) : centreOf x t ∈ p.cell ↔ centreOf y t' ∈ p'.cell := by
  have hp := T.panel h hc
  by_cases hs : ∃ a s u, p.request = .sweep a s u
  · obtain ⟨a, s, u, hs⟩ := hs
    rw [mem_sweep hs, mem_sweep (h.request.trans hs)]
    constructor
    · rintro ⟨i, e, h1, h2⟩
      obtain ⟨z, w, f, g1, g2, g3, g4, g5, g6, g7⟩ := h.move i e h1
      refine ⟨i, f, g3, h2.imp (T.disk g7.child g7.loc g7.loc' ht).1 ?_⟩
      rintro ⟨z', h3, h4⟩
      obtain rfl := Option.some.inj (h3.symm.trans g1)
      exact ⟨w, g2, (T.exposed g4 g5 g6 g7 ht).1 h4⟩
    · rintro ⟨i, f', h1, h2⟩
      have h0 := forall₂_get h.events i
      rw [h1] at h0
      obtain ⟨e, he, -⟩ := option_rel_right h0 rfl
      obtain ⟨z, w, f, g1, g2, g3, g4, g5, g6, g7⟩ := h.move i e he
      obtain rfl := Option.some.inj (h1.symm.trans g3)
      refine ⟨i, e, he, h2.imp (T.disk g7.child g7.loc g7.loc' ht).2 ?_⟩
      rintro ⟨z', h3, h4⟩
      obtain rfl := Option.some.inj (h3.symm.trans g2)
      exact ⟨z, g1, (T.exposed g4 g5 g6 g7 ht).2 h4⟩
  · have e1 := h.start
    have e2 := h.stop
    have e3 := h.request
    have e4 := h.after
    have e5 := h.before
    obtain ⟨r, a, b, z, w, l, i, j⟩ := p
    obtain ⟨r', a', b', z', w', l', i', j'⟩ := p'
    dsimp only at e1 e2 e3 e4 e5 hs
    subst e1 e2 e3
    cases r' with
    | central t u => exact absurd rfl (hc t u)
    | sweep a s u => exact absurd ⟨a, s, u, rfl⟩ hs
    | fresh a => exact Iff.rfl
    | bridge a κ =>
      change _ ∈ (z.map activeEdgeTrace).getD ∅ ↔ _ ∈ (z'.map activeEdgeTrace).getD ∅
      cases e5 with
      | none => exact Iff.rfl
      | some => exact iff_of_false (fun h => P874.edge_centre h) (fun h => P874.edge_centre h)
    | face a κ =>
      change _ ∈ RingPanel.slice _ _ _ ↔ _ ∈ RingPanel.slice _ _ _
      rw [T.slice hp ht, hp.outer]
    | chunk a κ s u => exact T.slice hp ht _ _
    | terminal a s =>
      change _ ∈ (w.map (·.disk.cell)).getD ∅ ↔ _ ∈ (w'.map (·.disk.cell)).getD ∅
      cases e4 with
      | none => exact Iff.rfl
      | some h9 => exact T.disk h9.rel.1 h9.loc h9.loc' ht

/-- **Corresponding darts belong to corresponding pieces.** -/
theorem Twin.owned {p : MosaicPiece x} {p' : MosaicPiece y} (h : PcR T.W p p') :
    (∀ s s', T.W.rel s s' → (s ∈ p.ownedDarts ↔ s' ∈ p'.ownedDarts)) ∧ ∀ s' ∈ p'.ownedDarts, ∃ s, T.W.rel s s' := by
  obtain ⟨h1, -, -, -, -, h2, h3, h4, -⟩ := h
  obtain ⟨r, a, b, z, w, l, i, j⟩ := p
  obtain ⟨r', a', b', z', w', l', i', j'⟩ := p'
  dsimp only at h1 h2 h3 h4
  subst h1
  cases r' with
  | terminal a t =>
    change (∀ s s', T.W.rel s s' → (s ∈ (w.map fun z => Set.range z.disk.dart).getD ∅ ↔ s' ∈ (w'.map fun z => Set.range z.disk.dart).getD ∅)) ∧
      ∀ s' ∈ (w'.map fun z => Set.range z.disk.dart).getD ∅, _
    cases h3 with
    | none => exact ⟨fun _ _ _ => Iff.rfl, fun s h => h.elim⟩
    | some h => exact ⟨fun s s' hs => T.range h.rel.1 hs, (range_dom h.rel.1).2⟩
  | sweep a t u =>
    change (∀ s s', T.W.rel s s' → ((∃ e ∈ l, s ∈ Set.range e.child.dart) ↔ ∃ e ∈ l', s' ∈ Set.range e.child.dart)) ∧
      ∀ s', (∃ e ∈ l', s' ∈ Set.range e.child.dart) → _
    refine ⟨fun s s' hs => ⟨?_, ?_⟩, ?_⟩
    · rintro ⟨e, he, h5⟩
      obtain ⟨n, hn⟩ := List.mem_iff_getElem?.1 he
      have h6 := forall₂_get h4 n
      rw [hn] at h6
      cases hf : l'[n]? with
      | none => rw [hf] at h6; cases h6
      | some f => rw [hf] at h6; cases h6 with
        | some h6 => exact ⟨f, List.mem_of_getElem? hf, (T.range h6.child hs).1 h5⟩
    · rintro ⟨f, hf, h5⟩
      obtain ⟨n, hn⟩ := List.mem_iff_getElem?.1 hf
      obtain ⟨e, he, h6⟩ := option_rel_right (forall₂_get h4 n) hn
      exact ⟨e, List.mem_of_getElem? he, (T.range h6.child hs).2 h5⟩
    · rintro s' ⟨f, hf, h5⟩
      obtain ⟨n, hn⟩ := List.mem_iff_getElem?.1 hf
      obtain ⟨e, he, h6⟩ := option_rel_right (forall₂_get h4 n) hn
      exact (range_dom h6.child).2 _ h5
  | bridge a κ =>
    change (∀ s s', T.W.rel s s' → (((∃ v, z = some v ∧ s ∈ Set.range v.disk.dart) ∧ ∀ e ∈ l, s ∉ Set.range e.child.dart ∧
        s ∉ Set.range e.after.disk.dart) ↔ ((∃ v, z' = some v ∧ s' ∈ Set.range v.disk.dart) ∧ ∀ e ∈ l', s' ∉ Set.range e.child.dart ∧
        s' ∉ Set.range e.after.disk.dart))) ∧ ∀ s', ((∃ v, z' = some v ∧ s' ∈ Set.range v.disk.dart) ∧ _) → _
    have hev : ∀ s s', T.W.rel s s' → ((∀ e ∈ l, s ∉ Set.range e.child.dart ∧ s ∉ Set.range e.after.disk.dart) ↔
        ∀ e ∈ l', s' ∉ Set.range e.child.dart ∧ s' ∉ Set.range e.after.disk.dart) := by
      intro s s' hs
      clear h2 h3
      induction h4 with
      | nil => simp
      | cons h5 _ ih => rw [List.forall_mem_cons, List.forall_mem_cons, ih, T.range h5.child hs, T.range h5.after.rel.1 hs]
    cases h2 with
    | none => exact ⟨fun s s' hs => by simp, fun s' ⟨⟨v, h, _⟩, _⟩ => by cases h⟩
    | @some v v' h =>
      refine ⟨fun s s' hs => and_congr ?_ (hev s s' hs), ?_⟩
      · simp only [Option.some.injEq, exists_eq_left']; exact T.range h.rel.1 hs
      · rintro s' ⟨⟨u, hu, h5⟩, -⟩
        cases hu
        exact (range_dom h.rel.1).2 _ h5
  | _ => exact ⟨fun _ _ _ => Iff.rfl, fun s h => h.elim⟩
end one
end CriticalFK.P1972
