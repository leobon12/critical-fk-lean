import CriticalFK.P865Rings

/-! P865: who owns a triangle of a designated ring. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P865
open I01 S03 P873 P872

variable {x : PalmSample} {P : ℝ} {q : MosaicRequests} {m : MosaicMarks}

/-- **The owner.** A triangle which a designated ring step exposes lies in slices of this ring only. -/
theorem owner (A : Adm x P q m) {i0 r0} (h0 : q[i0]? = some r0) (hr0 : isRing r0 = true) {e}
    (he : (mosaicTrace x r0.address)[(readMosaicPiece x P q m i0 r0).first]? = some e) {t}
    (ht : (.inl t) ∈ At x r0.address (readMosaicPiece x P q m i0 r0).first \ range e.child.dart)
    {i r} (hi : q[i]? = some r) (hct : centreOf x t ∈ (readMosaicPiece x P q m i r).cell) :
    isRing r = true ∧ r.address = r0.address ∧
      (readMosaicPiece x P q m i r).first = (readMosaicPiece x P q m i0 r0).first := by
  have hv0 := A.valid i0 r0 h0
  have hv := A.valid i r hi
  obtain ⟨hj0, hc0⟩ := ring_jump hr0
  obtain ⟨c, e', z, side, runs, hc, he', hz, -, hl0, hs, hlt, hle, hcell⟩ := ring_read hr0 hv0
  obtain rfl := Option.some.inj (he.symm.trans he')
  set l := (readMosaicPiece x P q m i0 r0).first with hl
  have hn0 : (.inl t : TutteSide (ST1.representative x.2.1.1.1)) ∈ nameDarts x r0.address :=
    st_sub hc l (at_sub l ht.1)
  by_cases hr : IsCentral r
  · exfalso
    obtain ⟨u, v, rfl⟩ := hr
    obtain ⟨pair, hp⟩ := cut_of hc
    exact (P874.central_split x hp).2.2.2 _ _ t hct (in_roots hp hc hn0)
  -- a triangle of the slice itself
  have hx : Exact z.disk := (state_anti hc (Nat.zero_le _) (P874.requestState_zero hc) hz).1
  obtain ⟨z', hz', hpe, -, -, -⟩ := step_data hc he
  obtain rfl := Option.some.inj (hz.symm.trans hz')
  obtain ⟨t0, ht0⟩ := ring_letter hpe hx hs (o := (readMosaicPiece x P q m i0 r0).outerStart) (by omega)
  have ht0c : range (ST1.flagInclusion (ST1.representative x.2.1.1.1).1.val t0) ⊆ (readMosaicPiece x P q m i0 r0).cell := by
    rcases hcell with h | ⟨-, -, h⟩ <;> rw [h]
    · exact ht0.trans (slice_mono _ le_rfl hlt)
    · exact ht0.trans (slice_outer hs _ _)
  have ht0n : (.inl t0 : TutteSide (ST1.representative x.2.1.1.1)) ∈ nameDarts x r0.address := by
    refine st_sub hc l (at_sub l (exposed_at hc he hz ?_).1)
    unfold exposedOperation
    rw [hs]
    exact Or.inl (slice_outer hs _ _ (ht0 ⟨P874.centre, rfl⟩))
  have hne : ∀ {S : Set _}, i ≠ i0 → S ⊆ (readMosaicPiece x P q m i r).cell →
      range (ST1.flagInclusion (ST1.representative x.2.1.1.1).1.val t0) ⊆ S → False := fun h h1 h2 =>
    (A.apart i r i0 r0 hi h0 h).2 t0 ⟨h2.trans h1, ht0c⟩
  obtain ⟨c', hc'⟩ := caller_of hv hr
  have hcase := centre_cases hv hr hct
  have hin : (.inl t : TutteSide (ST1.representative x.2.1.1.1)) ∈ nameDarts x r.address := by
    rcases hcase with ⟨-, l', -, -, h⟩ | ⟨-, h⟩ | ⟨-, e1, -, h, -⟩
    · exact st_sub hc' _ (at_sub _ h)
    · exact st_sub hc' _ h
    · exact st_sub hc' _ (at_sub _ h)
  have o0 : Occurs q r0.address := ⟨r0, List.mem_of_getElem? h0, hc0, .refl⟩
  have o1 : Occurs q r.address := ⟨r, List.mem_of_getElem? hi, hr, .refl⟩
  have hself : ∀ {n : S12.Address} {l l' : ℕ} {d} (_ : mosaicCaller x n ≠ none),
      d ∈ At x n l → d ∈ At x n l' → l = l' := by
    intro n l l' d hn h1 h2
    obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.mp hn
    by_contra h
    exact disjoint_left.mp (at_disj hc h) h1 h2
  have hca : mosaicCaller x r0.address ≠ none := by rw [hc]; simp
  have hca' : mosaicCaller x r.address ≠ none := by rw [hc']; simp
  have hR : isRing r = false → i ≠ i0 := by
    rintro h rfl
    obtain rfl := Option.some.inj (hi.symm.trans h0)
    rw [hr0] at h; cases h
  by_cases heq : r0.address = r.address
  · -- the same caller
    rw [← heq] at hcase
    rcases hcase with ⟨hk, l', h1, h2, h3⟩ | ⟨hk, h3⟩ | ⟨hj, e1, h1, h2⟩
    · obtain rfl := hself hca ht.1 h3
      have : i ≠ i0 := hR (by obtain ⟨u, v, rfl⟩ := hk; rfl)
      have := (compete A.toFine h0 hr0 hi heq.symm this).1 hk
      omega
    · have : i ≠ i0 := hR (by obtain ⟨u, rfl⟩ := hk; rfl)
      have := (compete A.toFine h0 hr0 hi heq.symm this).2.1 hk
      exact (disjoint_left.mp (at_st hc (show l < _ by omega)) ht.1 h3).elim
    · have hf := hself hca ht.1 h2.1
      refine ⟨?_, heq.symm, hf.symm⟩
      cases r with
      | bridge a ε =>
        exfalso
        obtain ⟨e2, s2, j2, -, h4, -, h5⟩ := bridge_kind hv
        have h6 : (mosaicTrace x r0.address)[l]? = some e2 := by
          rw [show r0.address = a from heq, hf]; exact h5
        rw [← Option.some.inj (he.symm.trans h6), hs] at h4
        cases h4
      | face => rfl
      | chunk => rfl
      | _ => cases hj
  rcases nest A.unique o0 o1 hc hc' with h | h | h
  · rcases Relation.ReflTransGen.cases_head h with h' | ⟨w, ⟨s, rfl⟩, hw⟩
    · exact absurd h' heq
    · -- a caller below the ring
      exfalso
      obtain ⟨d, hd, hsub⟩ := under_some hw hc'
      obtain ⟨l', e', he2, -, hn, ha⟩ := child_darts hd
      have h1 := hsub hin
      rw [hn] at h1
      obtain rfl := hself hca ht.1 (ha h1)
      obtain rfl := Option.some.inj (he.symm.trans he2)
      exact ht.2 h1
  · rcases Relation.ReflTransGen.cases_head h with h' | ⟨w, ⟨s, rfl⟩, hw⟩
    · exact absurd h'.symm heq
    · exfalso
      obtain ⟨d, hd, hsub⟩ := under_some hw hc
      obtain ⟨l', e', he2, -, hn, ha⟩ := child_darts hd
      have h1 := hsub hn0
      have h2 := hsub ht0n
      rw [hn] at h1 h2
      obtain ⟨z2, hz2, hpe2, hx2, -, -⟩ := step_data hc' he2
      rcases hcase with ⟨⟨u, v, hk⟩, l2, h3, h4, h5⟩ | ⟨⟨u, hk⟩, h3⟩ | ⟨-, e1, h3, h4⟩
      · obtain rfl := hself hca' h5 (ha h1)
        refine hne (hR (by rw [hk]; rfl)) (S := e'.child.cell) ?_ ((exact_event hx2 hpe2).1.good.range_subset h2)
        rw [hk] at h3 h4 ⊢
        exact subset_union_left.trans (sweep_covers hc' P q m i u v h3 h4 he2 hz2)
      · have hT : (readMosaicPiece x P q m i r).first ≤ l' := by
          by_contra h
          exact disjoint_left.mp (at_st hc' (not_le.mp h)) (ha h1) h3
        obtain ⟨y, hy, -⟩ := h3
        obtain ⟨hy1, hy2⟩ := state_anti hc' hT hy hz2
        have hyx := (state_anti hc' (Nat.zero_le _) (P874.requestState_zero hc') hy).1
        obtain ⟨z3, hz3, h5⟩ := at_sub _ (ha h2)
        obtain rfl := Option.some.inj (hz2.symm.trans hz3)
        refine hne (hR (by rw [hk]; rfl)) (S := y.disk.cell) ?_ (hyx.good.range_subset (hy2 h5))
        rw [hk] at hy ⊢
        have : (readMosaicPiece x P q m i (.terminal r.address u)).after = some y := hy
        intro w hw'
        have h6 : (readMosaicPiece x P q m i (.terminal r.address u)).cell = y.disk.cell := by
          have : (readMosaicPiece x P q m i (.terminal r.address u)).cell = ((readMosaicPiece x P q m i
            (.terminal r.address u)).after.map (·.disk.cell)).getD ∅ := rfl
          rw [this, ‹(readMosaicPiece x P q m i (.terminal r.address u)).after = some y›]; rfl
        rw [h6]; exact hw'
      · obtain rfl := hself hca' h4.1 (ha h1)
        obtain rfl := Option.some.inj (h3.symm.trans he2)
        exact h4.2 h1
  · exact (disjoint_left.mp h hn0 hin).elim

end CriticalFK.P865
