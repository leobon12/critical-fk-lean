import CriticalFK.P2256Chain

/-! P2256, part 6: what a working piece sees of the labels of a passage, with the case kept (`seen_three`): no label; the end of the passage itself; the sides of the same caller, or of a caller below, strictly earlier; the rim of a caller below at its start.
The case distinctions are those of `P2254.seen_long`. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P2256
open I01 S08 P799 P961 P965 P1645 P872 P865 P1514 P1647 P2254
open P873 (IsCentral)
open P1680 (Parent)
open P2255 (Soon)

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {m : MosaicMarks} {n n' : S12.Address} {h : ℕ} {S : ℕ → List (ℕ × ℕ)} {X : ℕ → List ℕ}

section kids
variable (E : Gem p ω h m)
include E

/-- **From a caller to the rim of a named child** which is born later. -/
theorem Own.kid {t : MosaicTime} (A : Own p ω h m X S n t) {s j0 : ℕ} {r0 : MosaicRequest}
    (hj : (mosaicRequests h)[j0]? = some r0) (h0 : ¬ IsCentral r0) (hf : ∀ a, r0 ≠ .fresh a) (hu : Under (P873.child n s) r0.address)
    (ho : (∀ᶠ j in atTop, stp p ω h m n t j < birthStep (p.finite j ω) n s) ∨ ∀ᶠ j in atTop, stp p ω h m n t j = birthStep (p.finite j ω) n s) :
    Ringed p ω h m X S (P873.child n s) := by
  have T := typ_of E.gen.env.set
  have hoc : Occurs (mosaicRequests h) (P873.child n s) := (occurs_of hj h0).up hu
  obtain ⟨i, r, hi, ha, hjmp, hd⟩ := birth_request T E.gen.env.adm hj h0 hf hu
  have hb : ∀ᶠ j in atTop, stp p ω h m n (.beforeJump i) j = birthStep (p.finite j ω) n s := hd.mono fun j hj => by simp [stp, requestStep, hj]
  have born : ∀ᶠ j in atTop, ∃ z e, BornAt (p.finite j ω) (p.scale j) h m n (P873.child n s) i z e ∧ ((∃ a b, e.step = .face a b) ↔ P1514.OfKind true s) := by
    filter_upwards [hb, trace_pos E.gen.env (named_of_occurs hoc)] with j h1 ⟨d, hd, _⟩
    obtain ⟨c, e, h2, h3, rfl⟩ := birth_full hd
    obtain ⟨z, hz, -⟩ := step_data h2 h3
    obtain ⟨e', _, -, h4, -, -, -, h5⟩ := birth_data hd
    cases h3.symm.trans h4
    exact ⟨z, e, ⟨⟨by rw [← h1] at hz; exact hz, by rw [← h1] at h3; exact h3⟩, c, h2, hd⟩, h5⟩
  have hl : Live p ω h m n (.beforeJump i) := by
    filter_upwards [born] with j ⟨z, e, ⟨⟨h1, h2⟩, c, h3, _⟩, _⟩
    exact ⟨c, z, h3, List.length_pos_of_mem (List.mem_of_getElem? h2), h1⟩
  have B := A.move E (.before hi ha hjmp) hl (ho.imp (fun h1 => by filter_upwards [h1, hb] with j a b; rwa [b])
    fun h1 => by filter_upwards [h1, hb] with j a b; rwa [b])
  refine B.child E hi ha hjmp (born.mono fun j ⟨z, e, h1, _⟩ => ⟨z, e, h1⟩) ((trace_pos E.gen.env (named_of_occurs hoc)).mono fun j ⟨_, _, h1⟩ => h1) ?_
  by_cases hk : P1514.OfKind true s
  · refine .inl (born.mono fun j ⟨z, e, h1, h2⟩ z' e' h3 => ?_)
    cases h1.1.2.symm.trans h3.2
    exact h2.2 hk
  · refine .inr (born.mono fun j ⟨z, e, h1, h2⟩ z' e' h3 => ?_)
    cases h1.1.2.symm.trans h3.2
    cases hs : e'.step with
    | face a b => exact (hk (h2.1 ⟨a, b, hs⟩)).elim
    | bridge a b => exact ⟨a, b, rfl⟩

/-- A line of children from a rim. -/
theorem Ringed.down {b : S12.Address} (hu : Under b n') (A : Ringed p ω h m X S b) {j0 : ℕ} {r0 : MosaicRequest}
    (hj : (mosaicRequests h)[j0]? = some r0) (h0 : ¬ IsCentral r0) (hf : ∀ a, r0 ≠ .fresh a) (hr : Under n' r0.address) : Ringed p ω h m X S n' := by
  induction hu with
  | refl => exact A
  | @tail v a _ hv ih =>
    obtain ⟨s, rfl⟩ := hv
    have hoc : Occurs (mosaicRequests h) (P873.child v s) := (occurs_of hj h0).up hr
    refine ((ih (.head ⟨s, rfl⟩ hr)).anch E).kid E hj h0 hf hr ?_
    rcases order (typ_of E.gen.env.set) (named_parent hoc) (u := .zero) (w := .birth s) trivial hoc with k | k | k
    · exact .inl k
    · exact .inr k
    · obtain ⟨j, hj⟩ := k.exists; exact (Nat.not_lt_zero _ hj).elim
end kids

/-- The side s0 of the caller at the cut u. -/
def endSide (p : PrimaryData Ω) (ω : Ω) (h : ℕ) (m : MosaicMarks) (n : S12.Address) (u : MosaicTime) (s0 : F14.Side) (j : ℕ) : List ℕ :=
  ((mosaicState (p.finite j ω) n (stp p ω h m n u j)).map fun z => z.frame.sideList s0).getD []

/-- The labels which the passage (n,t,u) created on the side s0. -/
abbrev made (p : PrimaryData Ω) (ω : Ω) (h : ℕ) (m : MosaicMarks) (n : S12.Address) (t u : MosaicTime) (s0 : F14.Side) (j : ℕ) : List (ℕ × ℕ) :=
  newLabels (p.finite j ω) (p.scale j) h m n t u s0

/-- What a piece on the caller n' sees at the cut t'. -/
inductive See (p : PrimaryData Ω) (ω : Ω) (h : ℕ) (m : MosaicMarks) (n : S12.Address) (u : MosaicTime) (X : ℕ → List ℕ) (S : ℕ → List (ℕ × ℕ)) (n' : S12.Address) (t' : MosaicTime) : Prop
  | off : Apart p ω h m S n' t' → See p ω h m n u X S n' t'
  | here : n' = n → (∀ᶠ j in atTop, stp p ω h m n u j = stp p ω h m n t' j) → See p ω h m n u X S n' t'
  | later : n' = n → (∀ᶠ j in atTop, stp p ω h m n u j < stp p ω h m n t' j) → See p ω h m n u X S n' t'
  | below : Ringed p ω h m X S n' → See p ω h m n u X S n' t'

section source
variable (E : Gem p ω h m) {i0 : ℕ} {t u : MosaicTime} (hi : (mosaicRequests h)[i0]? = some (.sweep n t u)) (s0 : F14.Side)
include E hi

/-- **The labels created by the passage** at its end. -/
theorem own_sweep : Own p ω h m (endSide p ω h m n u s0) (made p ω h m n t u s0) n u := by
  have hm := List.mem_of_getElem? hi
  have G := sweep_states E.gen.env hi
  have W : Wn p ω h m n t u := ⟨.sweep_first hm, .sweep_last hm, G.mono fun j ⟨_, _, _, _, _, _, _, h⟩ => h.le⟩
  have key : ∀ᶠ j in atTop, ∀ s k d, AtS p ω h m n u j (fun z => Ext z.frame s (made p ω h m n t u s0 j) k d) ↔ s = s0 ∧ lw p ω h m n s0 t u j + 1 ≤ k ∧ k < lw p ω h m n s0 u u j + 1 ∧ d = lw p ω h m n s0 u u j + 1 + -1 * k := by
    filter_upwards [G] with j ⟨c, z, w, h1, h2, h3, h4, h5⟩ s k d
    rw [AtS.iff h4, ext_sweep h1 h2 h5.le h3 h4 s0 (newLabels_eq h3 h4), lw_len]; rfl
  refine ⟨sweep_mine E.gen hi s0, fun s => ⟨-1, .inr rfl, ?_⟩, ?_, [fun _ => 0], fun q hq => .inl (.of_forall fun j => by obtain rfl := List.mem_singleton.1 hq; rfl), .of ?_⟩
  · by_cases hs : s = s0
    · subst hs
      refine .one (c := fun j => lw p ω h m n s u u j + 1) (QA.sweep E (G.mono fun j ⟨c, _, _, h, _⟩ => ⟨c, h⟩) s W) ?_
      filter_upwards [key] with j hj k d
      rw [hj]; simp only [true_and]
    · refine .none ?_
      filter_upwards [key] with j hj k d
      rw [hj]; exact fun h => hs h.1
  · filter_upwards [key] with j hj z hz s k d hd
    have := (hj s k d).1 ⟨z, hz, hd⟩
    omega
  · filter_upwards [G] with j ⟨c, z, w, h1, h2, h3, h4, h5⟩ w0
    have vw := valid_state h1 h2 h4
    have e : endSide p ω h m n u s0 j = w.frame.sideList s0 := by simp [endSide, h4]
    have nd := P2253.side_nodup vw.2.1 s0
    have o : offs [fun _ : ℕ => (0:ℤ)] j = {0} := by ext c; simp [offs]
    rw [e, o]
    refine ⟨c, w, h1, h2, h4, oldBoundary_of_subset vw.1 fun _ h => P2253.side_bd vw h, fun s => ?_⟩
    by_cases hs : s0 = s
    · subst hs; exact ⟨.refl nd, .refl nd⟩
    · have : ∀ v ∈ w.frame.sideList s0, v ∉ w.frame.sideList s := fun v k1 k2 => hs (by
        obtain ⟨_, k1⟩ := List.mem_iff_getElem?.1 k1
        obtain ⟨_, k2⟩ := List.mem_iff_getElem?.1 k2
        exact (side_unique vw.2.1 k1 k2).1)
      exact ⟨.none this, .none this⟩

/-- **What a working piece sees of the labels of the passage.** -/
theorem seen_three {i' : ℕ} {r' : MosaicRequest} (hi' : (mosaicRequests h)[i']? = some r') (h0 : ¬ IsCentral r') (hf : ∀ a, r' ≠ .fresh a) {t' : MosaicTime}
    (hw : P1514.Works (mosaicRequests h) r'.address i' r')
    (ht' : ∀ᶠ j in atTop, stp p ω h m r'.address t' j = (readMosaicPiece (p.finite j ω) (p.scale j) (mosaicRequests h) m i' r').first)
    (hsw : ∀ j, (readMosaicPiece (p.finite j ω) (p.scale j) (mosaicRequests h) m i' r').Valid (p.scale j) (mosaicRequests h) m →
      (readMosaicPiece (p.finite j ω) (p.scale j) (mosaicRequests h) m i' r').first ≤ (readMosaicPiece (p.finite j ω) (p.scale j) (mosaicRequests h) m i' r').last)
    (hr' : (∃ a b c, r' = .sweep a b c) ∨ ∃ a b, r' = .terminal a b) :
    See p ω h m n u (endSide p ω h m n u s0) (made p ω h m n t u s0) r'.address t' := by
  have T := typ_of E.gen.env.set
  have hnc : ¬ IsCentral (.sweep n t u) := by rintro ⟨_, _, h⟩; cases h
  have hn : Named (mosaicRequests h) n := named_of_occurs (occurs_of hi hnc)
  have hn' : Named (mosaicRequests h) r'.address := named_of_occurs (occurs_of hi' h0)
  have G := sweep_states E.gen.env hi
  have w0 : P1514.Works (mosaicRequests h) n i0 (.sweep n t u) := ⟨hi, rfl, .inl rfl⟩
  have lab : ∀ j, vl p ω h m n (.last i0) j = stp p ω h m n u j := fun j => by rw [vl, P1514.val, lastAt_eq hi]; rfl
  have mem : ∀ᶠ j in atTop, ∃ c z w, mosaicCaller (p.finite j ω) n = some c ∧ 0 < (mosaicTrace (p.finite j ω) n).length ∧ mosaicState (p.finite j ω) n (stp p ω h m n t j) = some z ∧
      mosaicState (p.finite j ω) n (stp p ω h m n u j) = some w ∧ stp p ω h m n t j < stp p ω h m n u j ∧
      ∀ v ∈ Lb (made p ω h m n t u s0 j), v ∈ w.disk.boundary ∧ v ∉ z.disk.boundary := by
    filter_upwards [G] with j ⟨c, z, w, h1, h2, h3, h4, h5⟩
    refine ⟨c, z, w, h1, h2, h3, h4, h5, fun v hv => ?_⟩
    rw [made, newLabels_eq h3 h4] at hv
    obtain ⟨⟨v, d⟩, h6, rfl⟩ := List.mem_map.1 hv
    obtain ⟨h7, h8⟩ := List.mem_filter.1 h6
    refine ⟨(mem_boundary (valid_state h1 h2 h4)).2 ?_, by simpa using h8⟩
    rcases mem_sideLabels.1 h7 with ⟨-, h9⟩ | ⟨k, -, h9⟩
    · exact .inl h9
    · exact .inr (.inr ⟨s0, k, h9⟩)
  by_cases e1 : r'.address = n
  · have ev : ∀ᶠ j in atTop, vl p ω h m n (.first i') j = stp p ω h m n t' j := by
      filter_upwards [ht'] with j hj
      rw [vl, P1514.val, firstAt_eq hi', ← hj, e1]
    rcases order T hn (u := .last i0) (w := .first i') ⟨_, w0⟩ ⟨r', e1 ▸ hw⟩ with k | k | k
    · exact .later e1 (by filter_upwards [k, ev] with j a b; rwa [lab, b] at a)
    · exact .here e1 (by filter_upwards [k, ev] with j a b; rwa [lab, b] at a)
    · refine .off ?_
      filter_upwards [mem, k, ht', sit_ev T, E.gen.env.adm] with j ⟨c, z, w, h1, _, h2, h3, h4, h5⟩ h6 h7 Z hA y hy v hv hm
      refine (h5 v hv).2 (none_above Z hn' h1 h2 h3 h4.le hy (.inl ⟨e1, ?_⟩) (h5 v hv).1 hm)
      rw [h7]
      rw [lab, vl, P1514.val, firstAt_eq hi'] at h6
      by_cases hii : i' = i0
      · subst hii
        obtain rfl := Option.some.inj (hi.symm.trans hi')
        exact le_rfl
      · have hs := (adm_of hA).separate i0 _ i' r' hi hi' (Ne.symm hii)
        have hle := hsw j (Z.valid i' r' hi')
        have h8 : (readMosaicPiece (p.finite j ω) (p.scale j) (mosaicRequests h) m i0 (.sweep n t u)).first = stp p ω h m n t j := rfl
        have h9 : (readMosaicPiece (p.finite j ω) (p.scale j) (mosaicRequests h) m i0 (.sweep n t u)).last = stp p ω h m n u j := rfl
        unfold MosaicPiece.Separate at hs
        rw [request_eq, request_eq] at hs
        rcases hr' with ⟨a, b, c, rfl⟩ | ⟨a, b, rfl⟩
        · rcases hs e1.symm with k | k | ⟨k, -⟩
          · omega
          · omega
          · cases k
        · have := hs e1.symm; omega
  by_cases e2 : ∃ s, Under (P873.child n s) r'.address
  · obtain ⟨s, hu⟩ := e2
    have hoc : Occurs (mosaicRequests h) (P873.child n s) := (occurs_of hi' h0).up hu
    have R : Ringed p ω h m (endSide p ω h m n u s0) (made p ω h m n t u s0) (P873.child n s) := by
      rcases order T hn (u := .last i0) (w := .birth s) ⟨_, w0⟩ hoc with k | k | k
      · exact (own_sweep E hi s0).kid E hi' h0 hf hu (.inl (k.mono fun j hj => by rwa [lab] at hj))
      · exact (own_sweep E hi s0).kid E hi' h0 hf hu (.inr (k.mono fun j hj => by rwa [lab] at hj))
      · refine .none ?_
        filter_upwards [mem, k, trace_pos E.gen.env (named_of_occurs hoc)] with j ⟨c, z, w, h1, h2', h2, h3, h4, h5⟩ h6 ⟨c', h7, h8⟩
        have off : ∀ d ∈ range c'.disk.dart, sideNumber d ∉ w.disk.boundary := fun d hd hm => by
          obtain ⟨e, c1, -, -, -, k1, k2, -⟩ := birth_data h7
          rw [← nameDarts_eq h7, k1] at hd
          obtain ⟨d', hd', h9⟩ := slot_of hm
          obtain rfl := P656.sideNumber_injective h9
          rw [lab] at h6
          exact Set.disjoint_left.mp (at_st h1 h6) (k2 hd) ⟨w, h3, hd'⟩
        refine ⟨c', h7, h8, fun d hd => ⟨fun hm => off d hd (h5 _ hm).1, fun hm => off d hd ?_⟩⟩
        simp only [endSide, h3, Option.map_some, Option.getD_some] at hm
        exact P2253.side_bd (valid_state h1 h2' h3) hm
    exact .below (R.down E hu hi' h0 hf .refl)
  · refine .off ?_
    filter_upwards [mem, sit_ev T, E.gen.env.adm, trace_pos E.gen.env hn'] with j ⟨c, z, w, h1, _, h2, h3, h4, h5⟩ Z hA ⟨c', h6, _⟩ y hy v hv hm
    rcases nest Z (births_of Z (adm_of hA).unique) hn hn' with k | k | k | k
    · exact e1 k.symm
    · exact e2 k
    · exact (h5 v hv).2 (none_above Z hn' h1 h2 h3 h4.le hy (.inr k) (h5 v hv).1 hm)
    · obtain ⟨d, hd, e⟩ := mem_name h1 h3 (h5 v hv).1
      obtain ⟨d', hd', e'⟩ := mem_name h6 hy hm
      obtain rfl := P656.sideNumber_injective (e.trans e'.symm)
      exact Set.disjoint_left.mp k hd hd'
end source

end CriticalFK.P2256
