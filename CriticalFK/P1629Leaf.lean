import CriticalFK.P1629Limits

/-! P1629: `LeafSlot` is true. A slot `v` stands on the rim of a disk of the exploration exactly if its dart lies in the disk and the triangle `u` which
opens it does not (`rim_iff`). For a slot of a ring slice `u` belongs to the slice; for a slot of a disk retained at birth the dart belongs to the
terminal. So no other piece can use it. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1629
open I01 S03 ST1 P872 P873 P865
open P1685 (Opens slice_mem chunk_data piece_read sweep_data next_inj)

section disk
variable {n : ℕ+} {M : Decorated n} {D : EmbeddedDisk M}

/-- **Rims.** -/
theorem rim_iff (hD : Exact D) (hi : Function.Injective D.dart) {u : Flag n} {v : ℕ} (h : Opens M u v) :
    v ∈ D.boundary ↔ (∃ d ∈ range D.dart, sideNumber d = v) ∧ (.inl u : TutteSide M) ∉ range D.dart := by
  obtain ⟨w, q, h1, h2, h3⟩ := h
  rw [P1312.mem_boundary]
  constructor
  · rintro ⟨b, hb, hv⟩
    refine ⟨⟨_, ⟨b, rfl⟩, hv⟩, ?_⟩
    rintro ⟨a, ha⟩
    have c0 : diskCrossed D.filling.2 a := (hD.2.1 a).2 ⟨u, ha⟩
    have e1 : D.dart (diskNext D.filling.2 a) = .inl w := by rw [hD.2.2 a c0, ha, h1]
    have c1 : diskCrossed D.filling.2 (diskNext D.filling.2 a) := (hD.2.1 _).2 ⟨w, e1⟩
    have e2 : D.dart (diskNext D.filling.2 (diskNext D.filling.2 a)) = .inr q := by rw [hD.2.2 _ c1, e1, h2]
    have e3 : D.dart b = .inr q := P656.sideNumber_injective (hv.trans h3.symm)
    have e4 : diskNext D.filling.2 (diskNext D.filling.2 a) = b := hi (e2.trans e3.symm)
    have h4 : ¬ P490.Slot D.filling.2 a := fun h => h.uncrossed c0
    have h5 := (P490.triangle h4).1
    rw [e4] at h5
    exact P1312.next_uncrossed hb (h5 ▸ c0)
  · rintro ⟨⟨_, ⟨b, rfl⟩, hv⟩, hu⟩
    refine ⟨b, ?_, hv⟩
    by_contra hb
    have e3 : D.dart b = .inr q := P656.sideNumber_injective (hv.trans h3.symm)
    have c0 : ¬ diskCrossed D.filling.2 b := fun h => by
      obtain ⟨t, ht⟩ := (hD.2.1 b).1 h
      rw [e3] at ht; cases ht
    obtain ⟨h5, h | h | ⟨-, c1, c2⟩⟩ := P490.triangle hb
    · exact c0 h.1
    · exact c0 h.1
    · have e4 := hD.2.2 _ c2
      rw [h5, e3, hD.2.2 _ c1, ← h2, ← h1] at e4
      exact hu ⟨_, (next_inj (next_inj e4)).symm⟩

theorem centre_whole {t u : Flag n} {A : Set (FlagSphere M.1.val)} (ht : range (flagInclusion M.1.val t) ⊆ A)
    (h : flagInclusion M.1.val u P874.centre ∈ range (flagInclusion M.1.val t)) : range (flagInclusion M.1.val u) ⊆ A := by
  obtain ⟨p, hp⟩ := h
  obtain rfl := (P874.centre_flag hp.symm).2
  exact ht

end disk

variable {x : PalmSample} {P : ℝ} {h : ℕ} {m : MosaicMarks}

/-- The triangle at a slot of a slice lies in the slice. -/
theorem slice_opens (H : finiteMosaicAdmissible x P h m) {i : ℕ} {p : MosaicPiece x} (hp : (finiteMosaicPieces x P h m)[i]? = some p)
    (hq : p.request.isChunk = true) {o v} (hv : v ∈ P875.sliceLabels p o) : ∃ u, Opens (representative x.2.1.1.1) u v ∧
      range (flagInclusion (representative x.2.1.1.1).1.val u) ⊆ p.cell := by
  obtain ⟨hf, hs, -⟩ := chunk_data hp (H.2.1 p (List.mem_of_getElem? hp)) hq
  obtain ⟨k, a1, a2, -, a3⟩ := slice_mem.1 hv
  obtain ⟨u, h2, h3⟩ := hf.opens k v a3
  exact ⟨u, h3, (P1312.slice_flag a1 a2 h2 rfl).trans hs⟩

/-- A triangle which a step takes off lies in the step. -/
theorem step_whole {n : S12.Address} {c} (hc : mosaicCaller x n = some c) {l : ℕ} {e z} (he : (mosaicTrace x n)[l]? = some e)
    (hz : mosaicState x n l = some z) {u : Flag (ST4.size x.1)} (h : (.inl u : TutteSide (representative x.2.1.1.1)) ∈ At x n l) :
    range (flagInclusion (representative x.2.1.1.1).1.val u) ⊆ e.child.cell ∪ exposedOperation x.2.1 z e := by
  obtain ⟨z', hz', hv, hx, -, -⟩ := step_data hc he
  cases hz.symm.trans hz'
  obtain ⟨z', e', hz', he', h1, h2⟩ := h
  cases hz.symm.trans hz'
  cases he.symm.trans he'
  obtain ⟨g1, g2⟩ := exact_event hx hv
  have hm := hx.good.range_subset h1 ⟨P874.centre, rfl⟩
  have hin : flagInclusion (representative x.2.1.1.1).1.val u P874.centre ∈ e.child.cell →
      range (flagInclusion (representative x.2.1.1.1).1.val u) ⊆ e.child.cell ∪ exposedOperation x.2.1 z e := fun h =>
    (g1.good.range_subset (g1.good.centre_iff h)).trans subset_union_left
  have hcov := event_cover hx hv
  cases hs : e.step with
  | bridge s j =>
    rw [hs] at hcov
    rcases hcov hm with (h | h) | h
    · exact hin h
    · exact (P874.edge_centre h).elim
    · exact absurd (g2.good.centre_iff h) h2
  | face s runs =>
    rw [hs] at hcov
    rcases hcov.2 hm with (h | h) | h
    · exact hin h
    · obtain ⟨t1, ⟨k, a1, a2, u', hu, htu⟩, hq⟩ := mem_iUnion₂.mp h
      refine (centre_whole ?_ hq).trans subset_union_right
      unfold exposedOperation
      rw [hs]
      refine subset_trans ?_ subset_union_left
      refine P1312.slice_flag (Nat.zero_le _) ?_ hu htu
      exact panel_bound hs k
    · exact absurd (g2.good.centre_iff h) h2

/-- A dart which is lost between two states is taken off by a step between them. -/
theorem lost {n : S12.Address} {c} (hc : mosaicCaller x n = some c) {a : TutteSide (representative x.2.1.1.1)} (d : ℕ) :
    ∀ {l : ℕ} {z w}, mosaicState x n l = some z → mosaicState x n (l + d) = some w → a ∈ range z.disk.dart → a ∉ range w.disk.dart →
      ∃ j, l ≤ j ∧ j < l + d ∧ a ∈ At x n j := by
  induction d with
  | zero => intro l z w hz hw h1 h2; cases hz.symm.trans hw; exact absurd h1 h2
  | succ d ih =>
    intro l z w hz hw h1 h2
    have hlen := P1374.state_length (by rw [hw]; rfl)
    have he : (mosaicTrace x n)[l]? = some (mosaicTrace x n)[l] := List.getElem?_eq_getElem (by omega)
    obtain ⟨-, -, -, -, -, hs⟩ := step_data hc he
    by_cases h3 : a ∈ range ((mosaicTrace x n)[l]).after.disk.dart
    · obtain ⟨j, h4, h5, h6⟩ := ih hs (by rw [← hw]; congr 1; omega) h3 h2
      exact ⟨j, by omega, by omega, h6⟩
    · exact ⟨l, le_rfl, by omega, z, _, hz, he, h1, h3⟩

/-- The darts of a disk retained at its birth belong to its terminal. -/
theorem leaf_owned {q : MosaicRequests} (A : Adm x P q m) {t : ℕ} {n : S12.Address} (ht : q[t]? = some (.terminal n .start)) {d}
    (hd : mosaicCaller x n = some d) : (readMosaicPiece x P q m t (.terminal n .start)).ownedDarts = nameDarts x n := by
  obtain ⟨z, hz, h0⟩ := A.alive t n .start ht
  have hz' : mosaicState x n 0 = some z := hz
  have : (readMosaicPiece x P q m t (.terminal n .start)).ownedDarts = range z.disk.dart := by
    unfold MosaicPiece.ownedDarts; rw [request_eq]; simp only [hz]; rfl
  rw [this, nameDarts_eq hd, P874.requestState_zero hd] at *
  cases hz'
  rfl

theorem leafSlot_of : LeafSlot := by
  intro x P h m H hq i t n p d v hp hpc hv ht hd hvd k p' hp' hU
  have A := adm_of H
  by_contra hne
  push Not at hne
  obtain ⟨hki, hkt⟩ := hne
  obtain ⟨u, hu, hui⟩ := slice_opens H hp hpc hv
  obtain ⟨hri, epi⟩ := piece_read hp
  obtain ⟨hrk, epk⟩ := piece_read hp'
  have hvalid := H.2.1 p' (List.mem_of_getElem? hp')
  -- the triangle is not in the piece `k`
  have hout : ¬ range (flagInclusion (representative x.2.1.1.1).1.val u) ⊆ p'.cell := fun h1 => by
    have := (A.apart i _ k _ hri hrk (Ne.symm hki)).2 u
    rw [← epi, ← epk] at this
    exact this ⟨hui, h1⟩
  -- the dart is not owned by the piece `k`
  obtain ⟨a, ha, hav⟩ := P874.boundary_side hvd
  have han : a ∈ nameDarts x n := by rw [nameDarts_eq hd]; exact ha
  have hown : a ∉ p'.ownedDarts := fun h1 => by
    have := (A.apart t _ k _ ht hrk (Ne.symm hkt)).1
    rw [leaf_owned A ht hd, ← epk] at this
    exact disjoint_left.1 this han h1
  rcases hU with ⟨hc', o, hv'⟩ | ⟨hs, z, w, hb, hw, hne⟩ | ⟨b, s, z, hr, haf, hvz⟩
  · obtain ⟨u', hu', h1⟩ := slice_opens H hp' hc' hv'
    exact hout (hu.unique hu' ▸ h1)
  · obtain ⟨b, t1, t2, hreq⟩ : ∃ b t1 t2, p'.request = .sweep b t1 t2 := by
      cases hr : p'.request with
      | sweep b t1 t2 => exact ⟨b, t1, t2, rfl⟩
      | _ => rw [hr] at hs; cases hs
    have hread : p' = readMosaicPiece x P (mosaicRequests h) m k (.sweep b t1 t2) := by rw [← hreq]; exact epk
    rw [hreq] at hrk
    have hz : mosaicState x b p'.first = some z := by rw [← hb, hread]; rfl
    have hw' : mosaicState x b p'.last = some w := by rw [← hw, hread]; rfl
    obtain ⟨cb, hcb⟩ := P1312.caller_of_state (x := x) (n := b) (l := p'.first) (by rw [hz]; rfl)
    have hlt : p'.first < p'.last := by
      have := hvalid.2.2.2
      rw [hreq] at this
      exact this.2.2.1
    have h0 : 0 < (mosaicTrace x b).length := by
      have := P1374.state_length (x := x) (n := b) (l := p'.last) (by rw [hw']; rfl)
      omega
    have vz := P1649.valid_state hcb h0 hz
    have vw := P1649.valid_state hcb h0 hw'
    obtain ⟨xz, -⟩ := state_anti hcb le_rfl hz hz
    obtain ⟨xw, hsub⟩ := state_anti hcb hlt.le hz hw'
    have hiz := rim_iff xz vz.1 hu
    have hiw := rim_iff xw vw.1 hu
    have hstep : ∀ {y}, y ∈ range z.disk.dart → y ∉ range w.disk.dart → ∃ j e z1, p'.first ≤ j ∧ j < p'.last ∧ y ∈ At x b j ∧
        (mosaicTrace x b)[j]? = some e ∧ mosaicState x b j = some z1 := fun {y} h1 h2 => by
      obtain ⟨j, j1, j2, j3⟩ := lost hcb (p'.last - p'.first) hz (by rw [Nat.add_sub_cancel' hlt.le]; exact hw') h1 h2
      obtain ⟨z1, e, j4, j5, -⟩ := id j3
      exact ⟨j, e, z1, j1, by omega, j3, j5, j4⟩
    by_cases hvw : v ∈ w.disk.boundary
    · -- the slot is new, so the sweep contains its triangle
      have hvz : v ∉ z.disk.boundary := fun h => hne (iff_of_true h hvw)
      obtain ⟨⟨a', ha', hav'⟩, h2⟩ := hiw.1 hvw
      have h3 : (.inl u : TutteSide (representative x.2.1.1.1)) ∈ range z.disk.dart := by
        by_contra h3
        exact hvz (hiz.2 ⟨⟨a', hsub ha', hav'⟩, h3⟩)
      obtain ⟨j, e, z1, j1, j2, j3, j4, j5⟩ := hstep h3 h2
      refine hout ((step_whole hcb j4 j5 j3).trans ?_)
      rw [hread] at j1 j2 ⊢
      exact sweep_covers hcb P (mosaicRequests h) m k t1 t2 j1 j2 j4 j5
    · -- the slot is gone, so a step takes off its dart
      have hvz : v ∈ z.disk.boundary := by by_contra h; exact hne (iff_of_false h hvw)
      obtain ⟨⟨a', ha', hav'⟩, h2⟩ := hiz.1 hvz
      obtain rfl := P656.sideNumber_injective (hav'.trans hav.symm)
      have h3 : a' ∉ range w.disk.dart := fun h3 => hvw (hiw.2 ⟨⟨a', h3, hav'⟩, fun h4 => h2 (hsub h4)⟩)
      obtain ⟨j, e, z1, j1, j2, j3, j4, j5⟩ := hstep ha' h3
      have hab : a' ∈ nameDarts x b := st_sub hcb j (at_sub j j3)
      have hchild : a' ∉ range e.child.dart := fun h4 => hown (by
        unfold MosaicPiece.ownedDarts
        rw [hreq]
        refine ⟨e, ?_, h4⟩
        have hev : p'.events = ((mosaicTrace x b).drop p'.first).take (p'.last - p'.first) := by rw [hread]; rfl
        rw [hev]
        refine List.mem_of_getElem? (i := j - p'.first) ?_
        rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop, Nat.add_sub_cancel' j1]
        exact j4)
      have hnc : ¬ IsCentral (.sweep b t1 t2) := by intro h; obtain ⟨_, _, h⟩ := h; cases h
      obtain ⟨S, J, i', t', hi', -⟩ := hq b ⟨_, List.mem_of_getElem? hrk, hnc, .refl⟩
      have key : ∀ ρ, Under ρ n → Under ρ b → False := by
        intro ρ g1 g2
        rcases compare g1 rfl g2 hd hcb with g | ⟨l', e', he', g⟩ | g
        · -- the caller of the sweep is the leaf
          obtain ⟨cb', -, ⟨y, hy⟩, hys⟩ := A.darts hi'
          have hti : t = i' := by
            by_contra hti
            have := (A.apart t _ i' _ ht hi' hti).1
            rw [leaf_owned A ht hd] at this
            exact disjoint_left.1 this (g (hys hy)) hy
          subst hti
          obtain ⟨rfl, -⟩ := MosaicRequest.terminal.inj (Option.some.inj (ht.symm.trans hi'))
          have hsep := A.separate t _ k _ ht hrk (Ne.symm hkt)
          have : (readMosaicPiece x P (mosaicRequests h) m k (.sweep n t1 t2)).last ≤ 0 := hsep rfl
          rw [← hread] at this
          omega
        · have h4 := g han
          have : j = l' := by
            by_contra hl
            exact disjoint_left.1 (at_disj hcb hl) j3 (child_at hcb he' h4)
          subst this
          obtain rfl := Option.some.inj (j4.symm.trans he')
          exact hchild h4
        · exact disjoint_left.1 g han hab
      obtain ⟨pair, hpair⟩ := cut_of hd
      have hroot : Disjoint (nameDarts x []) (nameDarts x [0]) := by
        rw [(root_darts hpair).1, (root_darts hpair).2]; exact (P874.central_split x hpair).1
      rcases under_root n with g1 | g1 <;> rcases under_root b with g2 | g2
      · exact key _ g1 g2
      · exact disjoint_left.1 hroot ((under_some g1 hd).choose_spec.2 han) ((under_some g2 hcb).choose_spec.2 hab)
      · exact disjoint_left.1 hroot ((under_some g2 hcb).choose_spec.2 hab) ((under_some g1 hd).choose_spec.2 han)
      · exact key _ g1 g2
  · refine hown ?_
    obtain ⟨a', ha', hav'⟩ := P874.boundary_side hvz
    obtain rfl := P656.sideNumber_injective (hav'.trans hav.symm)
    unfold MosaicPiece.ownedDarts
    rw [hr, haf]
    exact ha'

end CriticalFK.P1629
#print axioms CriticalFK.P1629.leafSlot_of
