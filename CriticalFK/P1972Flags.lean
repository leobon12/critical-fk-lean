import CriticalFK.P1972Cells
import CriticalFK.P1315Flags
import CriticalFK.P1404Soft

/-! P1972: cover, separation and owned darts go over from one map to the other. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1972
open I01 S03 S08 S48 P656 P659
open P865 (centreOf)

variable {x y : PalmSample}

/-- Range of a flag. -/
abbrev flagSet (v : PalmSample) (t : ST1.Flag (ST4.size v.1)) := range (ST1.flagInclusion (Mp v).1.val t)

/-- A set which contains a flag as soon as it contains its centre. -/
def Fullset {v : PalmSample} (S : Set (ST1.FlagSphere (Mp v).1.val)) : Prop := ∀ t, centreOf v t ∈ S → flagSet v t ⊆ S

section one
variable {v : PalmSample}

theorem full_disk {D : Dk v} (h : Located D) : Fullset D.cell := fun _ ht => (good_of h).range_subset ((centre_disk h).1 ht)

theorem full_slice (r : RingPanel (Mp v)) (lo hi : ℕ) : Fullset (r.slice lo hi) := by
  intro t ht
  obtain ⟨i, u, a⟩ := centre_slice.1 ht
  exact fun o ho => mem_iUnion₂.mpr ⟨t, ⟨i, a.1, a.2.1, u, a.2.2⟩, ho⟩

theorem full_edge (z : PeelState (Mp v)) : Fullset (activeEdgeTrace z) := fun _ ht => absurd ht P874.edge_centre

theorem full_union {S S' : Set (ST1.FlagSphere (Mp v).1.val)} (h : Fullset S) (h' : Fullset S') : Fullset (S ∪ S') := by
  rintro t (ht | ht)
  · exact (h t ht).trans subset_union_left
  · exact (h' t ht).trans subset_union_right

theorem full_exposed (z : PeelState (Mp v)) (e) : Fullset (exposedOperation v.2.1 z e) := by
  unfold exposedOperation
  cases e.step
  · exact full_edge z
  · exact full_union (full_slice _ _ _) (full_edge z)

/-- What one piece needs: its disks are located. -/
def LocP (p : MosaicPiece v) : Prop := (∀ e ∈ p.events, Located e.child) ∧ ∀ z, p.after = some z → Located z.disk

theorem full_cell {p : MosaicPiece v} (h : LocP p) : Fullset p.cell := by
  by_cases hs : ∃ a s u, p.request = .sweep a s u
  · obtain ⟨a, s, u, hs⟩ := hs
    intro t ht
    obtain ⟨i, e, h1, h2⟩ := (mem_sweep hs).1 ht
    intro o ho
    refine (mem_sweep hs).2 ⟨i, e, h1, ?_⟩
    rcases h2 with h2 | ⟨z, h3, h4⟩
    · exact .inl (full_disk (h.1 e (List.mem_of_getElem? h1)) t h2 ho)
    · exact .inr ⟨z, h3, full_exposed z e t h4 ho⟩
  · obtain ⟨r, a, b, z, w, l, i, j⟩ := p
    dsimp only at hs
    cases r with
    | sweep a s u => exact absurd ⟨a, s, u, rfl⟩ hs
    | fresh a => exact fun t ht => ht.elim
    | bridge a κ =>
      cases z with
      | none => exact fun t ht => ht.elim
      | some z => exact full_edge z
    | terminal a s =>
      cases w with
      | none => exact fun t ht => ht.elim
      | some w => exact full_disk (h.2 w rfl)
    | _ => exact full_slice _ _ _

/-- Flags of a piece which is not central have a property which holds on its disks and rings. -/
theorem dom_side {p : MosaicPiece v} (hc : ∀ t u, p.request ≠ .central t u) (h : LocP p) (R : ST1.Flag (ST4.size v.1) → Prop)
    (hs : ∀ t, R t → R (seam (Mp v) t)) (h1 : ∀ i u, p.panel.flag i = some u → R u)
    (h2 : ∀ i z e, p.events[i]? = some e → p.eventBefore i = some z → ∀ j u, (facePanel v.2.1 z e).flag j = some u → R u)
    (h3 : ∀ e ∈ p.events, ∀ t, .inl t ∈ range e.child.dart → R t)
    (h4 : ∀ z, p.after = some z → ∀ t, .inl t ∈ range z.disk.dart → R t) {t} (ht : centreOf v t ∈ p.cell) : R t := by
  have ring : ∀ (r : RingPanel (Mp v)) (lo hi : ℕ), (∀ i u, r.flag i = some u → R u) → centreOf v t ∈ r.slice lo hi → R t := by
    intro r lo hi hr ho
    obtain ⟨i, u, -, -, hu, htu⟩ := centre_slice.1 ho
    rcases P874.triangle_flags htu with rfl | h0
    · exact hr i _ hu
    · have h9 := hs _ (hr i u hu)
      rwa [h0, P70.seam_involutive] at h9
  by_cases hs : ∃ a s u, p.request = .sweep a s u
  · obtain ⟨a, s, u, hs⟩ := hs
    obtain ⟨i, e, g1, g2⟩ := (mem_sweep hs).1 ht
    rcases g2 with g2 | ⟨z, g3, g4⟩
    · exact h3 e (List.mem_of_getElem? g1) t ((centre_disk (h.1 e (List.mem_of_getElem? g1))).1 g2)
    · unfold exposedOperation at g4
      cases he : e.step with
      | bridge => rw [he] at g4; exact absurd g4 P874.edge_centre
      | face =>
        rw [he] at g4
        rcases g4 with g4 | g4
        · exact ring _ _ _ (h2 i z e g1 g3) g4
        · exact absurd g4 P874.edge_centre
  · obtain ⟨r, a, b, z, w, l, i, j⟩ := p
    dsimp only at hs hc
    cases r with
    | sweep a s u => exact absurd ⟨a, s, u, rfl⟩ hs
    | central s u => exact absurd rfl (hc s u)
    | fresh a => exact ht.elim
    | bridge a κ =>
      cases z with
      | none => exact ht.elim
      | some z => exact absurd ht P874.edge_centre
    | terminal a s =>
      cases w with
      | none => exact ht.elim
      | some w => exact h4 w rfl t ((centre_disk (h.2 w rfl)).1 ht)
    | _ => exact ring _ _ _ h1 ht

theorem central_mem {p : MosaicPiece v} {s u} (hr : p.request = .central s u) {t} : centreOf v t ∈ p.cell ↔
    ∃ i w, p.outerStart ≤ (centralPanel v).baseIndex i ∧ (centralPanel v).baseIndex i < p.outerStop ∧
      (centralPanel v).flag i = some w ∧ triangleOf (Mp v) t = triangleOf (Mp v) w := by
  obtain ⟨r, a, b, z, w, l, i, j⟩ := p
  dsimp only at hr
  subst hr
  exact centre_slice (r := centralPanel v)
end one

theorem PcR.locs {W : Across x.2.1 y.2.1} {p : MosaicPiece x} {p' : MosaicPiece y} (h : PcR W p p') : LocP p ∧ LocP p' := by
  refine ⟨⟨fun e he => ?_, fun z hz => ?_⟩, ⟨fun f hf => ?_, fun w hw => ?_⟩⟩
  · obtain ⟨n, hn⟩ := List.mem_iff_getElem?.1 he
    obtain ⟨-, -, f, -, -, -, -, -, -, h7⟩ := h.move n e hn
    exact h7.loc
  · have := h.after
    rw [hz] at this
    cases ha : p'.after with
    | none => rw [ha] at this; cases this
    | some w => rw [ha] at this; cases this with | some h => exact h.loc
  · obtain ⟨n, hn⟩ := List.mem_iff_getElem?.1 hf
    obtain ⟨e, -, h6⟩ := option_rel_right (forall₂_get h.events n) hn
    exact h6.loc'
  · obtain ⟨z, -, h6⟩ := option_rel_right h.after hw
    exact h6.loc'

section two
variable (T : Twin x y)
include T

theorem Twin.dom {p : MosaicPiece x} {p' : MosaicPiece y} (h : PcR T.W p p') (hc : ∀ t u, p.request ≠ .central t u) :
    (∀ t, centreOf x t ∈ p.cell → ∃ t', T.W.rel (.inl t) (.inl t')) ∧
    ∀ t', centreOf y t' ∈ p'.cell → ∃ t, T.W.rel (.inl t) (.inl t') := by
  have hp := T.panel h hc
  have up : ∀ {t b}, T.W.rel (.inl t) b → ∃ t', T.W.rel (.inl t) (.inl t') := fun {t b} hb => by
    obtain ⟨t', rfl⟩ := (T.cross hb).1 ⟨t, rfl⟩; exact ⟨t', hb⟩
  have down : ∀ {a t'}, T.W.rel a (.inl t') → ∃ t, T.W.rel (.inl t) (.inl t') := fun {a t'} hb => by
    obtain ⟨t, rfl⟩ := (T.cross hb).2 ⟨t', rfl⟩; exact ⟨t, hb⟩
  constructor
  · intro t ht
    refine dom_side hc h.locs.1 (fun t => ∃ t', T.W.rel (.inl t) (.inl t')) (fun t ⟨t', h⟩ => ⟨_, T.seam h⟩) ?_ ?_ ?_ ?_ ht
    · intro i u hu
      obtain ⟨u', v, b1, b2, b3⟩ := hp.flag i ⟨i.val, by rw [hp.len]; exact i.2⟩ rfl
      obtain rfl := Option.some.inj (hu.symm.trans b1)
      exact ⟨v, b3⟩
    · intro i z e he hz j u hu
      obtain ⟨z', w, f, g1, g2, g3, g4, g5, g6, g7⟩ := h.move i e he
      obtain rfl := Option.some.inj (hz.symm.trans g1)
      have hr := face_rings T g4 g5 g6 g7
      obtain ⟨u', v, b1, b2, b3⟩ := hr.flag j ⟨j.val, by rw [hr.len]; exact j.2⟩ rfl
      obtain rfl := Option.some.inj (hu.symm.trans b1)
      exact ⟨v, b3⟩
    · intro e he t ht
      obtain ⟨n, hn⟩ := List.mem_iff_getElem?.1 he
      obtain ⟨-, -, f, -, -, -, -, -, -, h7⟩ := h.move n e hn
      obtain ⟨b, hb⟩ := (range_dom h7.child).1 _ ht
      exact up hb
    · intro z hz t ht
      have h5 := h.after
      rw [hz] at h5
      cases ha : p'.after with
      | none => rw [ha] at h5; cases h5
      | some w =>
        rw [ha] at h5
        cases h5 with
        | some h5 =>
          obtain ⟨b, hb⟩ := (range_dom h5.rel.1).1 _ ht
          exact up hb
  · intro t ht
    refine dom_side (by rw [h.request]; exact hc) h.locs.2 (fun t' => ∃ t, T.W.rel (.inl t) (.inl t')) (fun t ⟨t', h⟩ => ⟨_, T.seam h⟩) ?_ ?_ ?_ ?_ ht
    · intro i u hu
      obtain ⟨u', v, b1, b2, b3⟩ := hp.flag ⟨i.val, by rw [← hp.len]; exact i.2⟩ i rfl
      obtain rfl := Option.some.inj (hu.symm.trans b2)
      exact ⟨u', b3⟩
    · intro i z e he hz j u hu
      obtain ⟨e', he', -⟩ := option_rel_right (forall₂_get h.events i) he
      obtain ⟨z', w, f, g1, g2, g3, g4, g5, g6, g7⟩ := h.move i e' he'
      obtain rfl := Option.some.inj (hz.symm.trans g2)
      obtain rfl := Option.some.inj (he.symm.trans g3)
      have hr := face_rings T g4 g5 g6 g7
      obtain ⟨u', v, b1, b2, b3⟩ := hr.flag ⟨j.val, by rw [← hr.len]; exact j.2⟩ j rfl
      obtain rfl := Option.some.inj (hu.symm.trans b2)
      exact ⟨u', b3⟩
    · intro e he t ht
      obtain ⟨n, hn⟩ := List.mem_iff_getElem?.1 he
      obtain ⟨_, -, h7⟩ := option_rel_right (forall₂_get h.events n) hn
      obtain ⟨b, hb⟩ := (range_dom h7.child).2 _ ht
      exact down hb
    · intro z hz t ht
      obtain ⟨_, -, h5⟩ := option_rel_right h.after hz
      obtain ⟨b, hb⟩ := (range_dom h5.rel.1).2 _ ht
      exact down hb

/-- No flag of a central piece is related. -/
theorem Twin.central_free {p : MosaicPiece x} {p' : MosaicPiece y} {s u} :
    (p.request = .central s u → ∀ t t', centreOf x t ∈ p.cell → ¬ T.W.rel (.inl t) (.inl t')) ∧
    (p'.request = .central s u → ∀ t t', centreOf y t' ∈ p'.cell → ¬ T.W.rel (.inl t) (.inl t')) := by
  constructor
  · intro hr t t' ht h
    obtain ⟨i, w, -, -, hw, htw⟩ := (central_mem hr).1 ht
    obtain ⟨w', hw', hn⟩ := T.flag i
    obtain rfl := Option.some.inj (hw.symm.trans hw')
    rcases P874.triangle_flags htw with rfl | rfl
    · exact hn _ h
    · exact hn _ (T.seam h)
  · intro hr t t' ht h
    obtain ⟨i, w, -, -, hw, htw⟩ := (central_mem hr).1 ht
    obtain ⟨w', hw', hn⟩ := T.flag' i
    obtain rfl := Option.some.inj (hw.symm.trans hw')
    rcases P874.triangle_flags htw with rfl | rfl
    · exact hn _ h
    · exact hn _ (T.seam h)

theorem Twin.base' (i' : Fin (centralPanel y).length) : ∃ i, i'.val = i.val ∧ (centralPanel y).baseIndex i' = (centralPanel x).baseIndex i :=
  ⟨⟨i'.val, by rw [← T.len]; exact i'.2⟩, rfl, T.base _ _ rfl⟩

/-- **The pieces of the second map cover the sphere.** -/
theorem Twin.cover {l : List (MosaicPiece x)} {l' : List (MosaicPiece y)} (h : List.Forall₂ (PcR T.W) l l')
    (hx : (⋃ p ∈ l, p.cell) = univ) : (⋃ p ∈ l', p.cell) = univ := by
  have key : ∀ t', ∃ p' ∈ l', centreOf y t' ∈ p'.cell := by
    intro t'
    have get : ∀ t, ∃ p p', p' ∈ l' ∧ PcR T.W p p' ∧ centreOf x t ∈ p.cell := by
      intro t
      obtain ⟨p, hp, ht⟩ := mem_iUnion₂.1 (hx.ge (mem_univ (centreOf x t)))
      obtain ⟨n, hn⟩ := List.mem_iff_getElem?.1 hp
      rcases P1404.rel_get h n with ⟨h1, -⟩ | ⟨a, b, h1, h2, h3⟩
      · rw [hn] at h1; cases h1
      · obtain rfl := Option.some.inj (hn.symm.trans h1)
        exact ⟨p, b, List.mem_of_getElem? h2, h3, ht⟩
    rcases T.all t' with ⟨a, ha⟩ | ⟨i', u', hu', htu⟩
    · obtain ⟨t, rfl⟩ := (T.cross ha).2 ⟨t', rfl⟩
      obtain ⟨p, p', h1, h2, h3⟩ := get t
      refine ⟨p', h1, (T.cell h2 (fun s u hr => ?_) ha).1 h3⟩
      exact (T.central_free (p := p) (p' := p')).1 hr t t' h3 ha
    · obtain ⟨i, hi, hb⟩ := T.base' i'
      obtain ⟨u, hu, hn⟩ := T.flag i
      obtain ⟨p, p', h1, h2, h3⟩ := get u
      by_cases hc : ∃ s u, p.request = .central s u
      · obtain ⟨s, r, hc⟩ := hc
        obtain ⟨j, w, a1, a2, a3, a4⟩ := (central_mem hc).1 h3
        have := P865.same_letter hu a3 a4
        refine ⟨p', h1, (central_mem (h2.request.trans hc)).2 ⟨i', u', ?_, ?_, hu', htu⟩⟩
        · rw [h2.start, hb, this]; exact a1
        · rw [h2.stop, hb, this]; exact a2
      · push Not at hc
        obtain ⟨t, ht⟩ := (T.dom h2 hc).1 u h3
        exact absurd ht (hn _)
  refine eq_univ_of_forall fun o => ?_
  obtain ⟨t, p, rfl⟩ := P1315.exists_flag o
  obtain ⟨p', hp', ht⟩ := key t
  obtain ⟨n, hn⟩ := List.mem_iff_getElem?.1 hp'
  obtain ⟨q, -, hq⟩ := option_rel_right (forall₂_get h n) hn
  exact mem_iUnion₂.2 ⟨p', hp', full_cell hq.locs.2 t ht ⟨p, rfl⟩⟩

omit T in
theorem apart_iff {v : PalmSample} {p q : MosaicPiece v} (hp : LocP p) (hq : LocP q) :
    p.Apart q ↔ ∀ t, ¬ (centreOf v t ∈ p.cell ∧ centreOf v t ∈ q.cell) :=
  forall_congr' fun t => not_congr ⟨fun h => ⟨h.1 ⟨_, rfl⟩, h.2 ⟨_, rfl⟩⟩, fun h => ⟨full_cell hp t h.1, full_cell hq t h.2⟩⟩

/-- **Two pieces of the second map have no common flag.** -/
theorem Twin.apart {p q : MosaicPiece x} {p' q' : MosaicPiece y} (hp : PcR T.W p p') (hq : PcR T.W q q') (h : p.Apart q) :
    p'.Apart q' := by
  rw [apart_iff hp.locs.1 hq.locs.1] at h
  rw [apart_iff hp.locs.2 hq.locs.2]
  rintro t' ⟨h1, h2⟩
  by_cases hc : ∃ s u, p.request = .central s u
  · obtain ⟨s, u, hc⟩ := hc
    by_cases hd : ∃ s u, q.request = .central s u
    · obtain ⟨s', u', hd⟩ := hd
      obtain ⟨i', w, a1, a2, a3, a4⟩ := (central_mem (hp.request.trans hc)).1 h1
      obtain ⟨j', w', b1, b2, b3, b4⟩ := (central_mem (hq.request.trans hd)).1 h2
      have := P865.same_letter a3 b3 (a4.symm.trans b4)
      obtain ⟨i, hi, hb⟩ := T.base' i'
      obtain ⟨r, hr, -⟩ := T.flag i
      rw [← this] at b1 b2
      rw [hb] at a1 a2 b1 b2
      rw [hp.start] at a1
      rw [hp.stop] at a2
      rw [hq.start] at b1
      rw [hq.stop] at b2
      exact h r ⟨(central_mem hc).2 ⟨i, r, a1, a2, hr, rfl⟩, (central_mem hd).2 ⟨i, r, b1, b2, hr, rfl⟩⟩
    · push Not at hd
      obtain ⟨t, ht⟩ := (T.dom hq hd).2 t' h2
      exact (T.central_free (p := p) (p' := p')).2 (hp.request.trans hc) t t' h1 ht
  · push Not at hc
    obtain ⟨t, ht⟩ := (T.dom hp hc).2 t' h1
    have hd : ∀ s u, q.request ≠ .central s u := fun s u hd =>
      (T.central_free (p := q) (p' := q')).2 (hq.request.trans hd) t t' h2 ht
    exact h t ⟨(T.cell hp hc ht).2 h1, (T.cell hq hd ht).2 h2⟩

theorem Twin.disjoint {p q : MosaicPiece x} {p' q' : MosaicPiece y} (hp : PcR T.W p p') (hq : PcR T.W q q')
    (h : Disjoint p.ownedDarts q.ownedDarts) : Disjoint p'.ownedDarts q'.ownedDarts := by
  refine Set.disjoint_left.2 fun s' h1 h2 => ?_
  obtain ⟨s, hs⟩ := (T.owned hp).2 s' h1
  exact Set.disjoint_left.1 h (((T.owned hp).1 s s' hs).2 h1) (((T.owned hq).1 s s' hs).2 h2)
end two
end CriticalFK.P1972
