import CriticalFK.P1688Arcs

/-! P1688: **`arcs`**: every list which `Sees` admits meets the rim of `b` in arcs. The cases: slices of the central ring, the two sides of a slice of a
designated ring, the sides of a sweep at its two ends, the rim which a designated bridge cuts off. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1688
open I01 S08 S03 P799 P965 P1645 P872 P865 P1514 P1647 P1648
open P873 (IsCentral)

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {m : MosaicMarks} {n b : S12.Address} {h : ℕ} {S : ℕ → List (ℕ × ℕ)}

/-- Labels on the rim of one root, seen at `b`. -/
theorem root_rim (E : Env p ω h m) (F : Fed h b) (hn : n = [] ∨ n = [0]) (R : RimOK p ω h m S n)
    (hs : ∀ᶠ j in atTop, ∀ v ∈ Lb (S j), v ∈ rimB (p.finite j ω) n) : RimOK p ω h m S b := by
  by_cases hu : Under n b
  · exact F.down E hu R
  have hN : Named (mosaicRequests h) n := hn.elim .inl fun h => .inr (.inl h)
  refine far_rim E F ?_
  filter_upwards [hs, sit_ev (typ_of E.set), trace_pos E hN, trace_pos E (named_of_occurs F.occurs)] with j h1 S ⟨c, h2, _⟩ ⟨c', h3, _⟩ v hv
  have h5 := h1 v hv
  rw [rimB_eq h2] at h5
  obtain ⟨d, hd, e⟩ := mem_name h2 (P874.requestState_zero h2) h5
  refine ⟨d, e, fun h4 => ?_⟩
  rcases hn with rfl | rfl
  · exact Set.disjoint_left.mp (roots_disjoint S) hd ((under_some ((under_root b).resolve_left hu) h3).choose_spec.2 h4)
  · exact Set.disjoint_left.mp (roots_disjoint S) ((under_some ((under_root b).resolve_right hu) h3).choose_spec.2 h4) hd

/-- The arcs of one list. -/
def Meets (p : PrimaryData Ω) (ω : Ω) (h : ℕ) (m : MosaicMarks) (b : S12.Address) (i κ : ℕ) : Prop :=
  ∃ S : ℕ → List (ℕ × ℕ), RimOK p ω h m S b ∧ ∀ᶠ j in atTop, ∀ v, v ∈ Lb (S j) ↔ v ∈ slotsOf (finiteMosaicPieces (p.finite j ω) (p.scale j) h m) i κ

theorem slots_at {x : PalmSample} {P : ℝ} {i : ℕ} {r : MosaicRequest} (hi : (mosaicRequests h)[i]? = some r) (κ : ℕ) :
    slotsOf (finiteMosaicPieces x P h m) i κ = reads (readMosaicPiece x P (mosaicRequests h) m i r) κ := by
  unfold slotsOf; rw [pieces_get, pieceAt, hi]; rfl

theorem meets_none (E : Env p ω h m) (F : Fed h b) {i κ : ℕ} (H : ∀ j, slotsOf (finiteMosaicPieces (p.finite j ω) (p.scale j) h m) i κ = []) :
    Meets p ω h m b i κ :=
  ⟨fun _ => [], far_rim E F (.of_forall fun j v hv => by simp [Lb] at hv), .of_forall fun j v => by rw [H]; rfl⟩

theorem chunk_read {x : PalmSample} {P : ℝ} {i : ℕ} {r : MosaicRequest} (hi : (mosaicRequests h)[i]? = some r) (hr : r.isChunk = true) (κ : ℕ) :
    slotsOf (finiteMosaicPieces x P h m) i κ = if κ < 2 then Lb (chartInterface x P h m (i, true, κ)) else [] := by
  rw [slots_at hi]
  unfold reads
  rw [ite_eq_left (show (readMosaicPiece x P (mosaicRequests h) m i r).request.isChunk = true by rw [request_eq]; exact hr)]
  have : chartInterface x P h m (i, true, κ) = ((readMosaicPiece x P (mosaicRequests h) m i r).outputs[κ]?).getD [] := by
    simp only [chartInterface, pieces_get, pieceAt, hi, Option.map_some, ite_true]
  rw [this]

theorem meets_chunk {i κ : ℕ} {r : MosaicRequest} (hi : (mosaicRequests h)[i]? = some r) (hr : r.isChunk = true)
    (hκ : κ < 2) (R : RimOK p ω h m (fun j => chartInterface (p.finite j ω) (p.scale j) h m (i, true, κ)) b) : Meets p ω h m b i κ :=
  ⟨_, R, .of_forall fun j v => by rw [chunk_read hi hr, ite_eq_left hκ]⟩

theorem meets_ring (E : Env p ω h m) (F : Fed h b) {i κ : ℕ} {r : MosaicRequest} (hi : (mosaicRequests h)[i]? = some r) (hr : isRing r = true)
    (hlt : r.address.length < b.length) (hab : r.address = b.take r.address.length) (hκ : κ < 2) : Meets p ω h m b i κ := by
  have hj := (ring_jump hr).1
  have hc : r.isChunk = true := by cases r <;> first | rfl | cases hr
  refine meets_chunk hi hc hκ ?_
  rcases κ with - | - | κ
  · have mem := outer_mem E hi hr
    refine above_rim E F hlt hab (in_state (mem.mono fun j ⟨c, z, w, h1, h2, h3, h4, h5⟩ => ⟨c, _, w, h1, h3, fun v hv => (h5 v hv).1⟩)) fun s hs => ?_
    refine kid_or_none E (outer_anch E hi hr) (w0 := .last i) ⟨r, hi, rfl, .inr (.inl hj)⟩ ?_ ?_ F hs
    · filter_upwards [jump_vl E hi hj] with j h1; omega
    · exact mem.mono fun j ⟨c, z, w, h1, h2, h3, h4, h5⟩ => ⟨w, h3, fun v hv => (h5 v hv).1⟩
  · have off : ∀ᶠ j in atTop, ∃ c, mosaicCaller (p.finite j ω) r.address = some c ∧
        ∀ v ∈ Lb (chartInterface (p.finite j ω) (p.scale j) h m (i, true, 1)), ∃ d ∈ At (p.finite j ω) r.address (stp p ω h m r.address (.beforeJump i) j), sideNumber d = v := by
      filter_upwards [inner_mem E hi hr] with j ⟨c, z, e, h1, h2, h3⟩
      refine ⟨c, h1, fun v hv => ?_⟩
      obtain ⟨-, d, h4, h5⟩ := h3 v hv
      exact ⟨d, child_at h1 h2.2 h4, h5⟩
    refine above_rim E F hlt hab ?_ fun s hs => born_or_none E hi hj (off.mono fun j ⟨_, _, h⟩ => h) (fun n' hn' hb => inner_rim E hi hr hn' hb) F hs
    filter_upwards [off] with j ⟨c, h1, h2⟩ v hv
    obtain ⟨d, h3, h4⟩ := h2 v hv
    exact ⟨d, st_sub h1 _ (at_sub _ h3), h4⟩
  · omega

theorem meets_side (E : Env p ω h m) (F : Fed h b) {t : MosaicTime} (ht : IsCut h n t) (hl : Live p ω h m n t) {w0 : Lab}
    (hw : IsLab (mosaicRequests h) n w0) (hv : ∀ᶠ j in atTop, vl p ω h m n w0 j = stp p ω h m n t j) (hlt : n.length < b.length) (hab : n = b.take n.length)
    (s0 : F14.Side) {i κ : ℕ} (H : ∀ᶠ j in atTop, ∀ z, mosaicState (p.finite j ω) n (stp p ω h m n t j) = some z →
      slotsOf (finiteMosaicPieces (p.finite j ω) (p.scale j) h m) i κ = z.frame.sideList s0) : Meets p ω h m b i κ := by
  obtain ⟨A, mem⟩ := side_anch E ht hl s0
  refine ⟨_, above_rim E F hlt hab (in_state ?_) fun s hs => kid_or_none E A hw hv mem F hs, ?_⟩
  · filter_upwards [mem, hl] with j ⟨w, h1, h2⟩ ⟨c, _, h3, _⟩
    exact ⟨c, _, w, h3, h1, h2⟩
  · filter_upwards [H, hl] with j h1 ⟨c, z, h2, h3, h4⟩ v
    rw [sideAt_eq h4, lb_zip, h1 z h4]

theorem meets_bridge (E : Env p ω h m) (F : Fed h b) {i : ℕ} {a : S12.Address} {ε : ℚ} (hi : (mosaicRequests h)[i]? = some (.bridge a ε))
    (hlt : a.length < b.length) (hab : a = b.take a.length) : Meets p ω h m b i 6 := by
  have hj : (MosaicRequest.bridge a ε).isJump = true := rfl
  let S : ℕ → List (ℕ × ℕ) := fun j => (slotsOf (finiteMosaicPieces (p.finite j ω) (p.scale j) h m) i 6).zipIdx
  -- the event
  have G : ∀ᶠ j in atTop, ∃ c z e, mosaicCaller (p.finite j ω) a = some c ∧ jumpAt (p.finite j ω) (p.scale j) h m a i z e ∧ Lb (S j) = e.child.boundary := by
    filter_upwards [E.set.legal.at hi] with j hv
    obtain ⟨e, s, k, h1, h2, -, h3⟩ := bridge_kind hv
    have h4 := (jump_first hj hi hv).1
    have h5 : stp p ω h m a (.beforeJump i) j = (readMosaicPiece (p.finite j ω) (p.scale j) (mosaicRequests h) m i (.bridge a ε)).first := by
      change designatedStep _ _ _ _ a i = _ at h4
      simp [stp, requestStep, h4]
    obtain ⟨c, hc⟩ := P1118.caller_of_trace h3
    obtain ⟨z, hz, -⟩ := step_data hc h3
    rw [← h5] at h3 hz
    refine ⟨c, z, e, hc, ⟨hz, h3⟩, ?_⟩
    rw [lb_zip, slots_at hi]
    unfold reads
    rw [request_eq, h1]
    simp [MosaicRequest.isChunk, MosaicRequest.isSweep, h2]
  have off : ∀ᶠ j in atTop, ∃ c, mosaicCaller (p.finite j ω) a = some c ∧
      ∀ v ∈ Lb (S j), ∃ d ∈ At (p.finite j ω) a (stp p ω h m a (.beforeJump i) j), sideNumber d = v := by
    filter_upwards [G] with j ⟨c, z, e, h1, h2, h3⟩
    refine ⟨c, h1, fun v hv => ?_⟩
    rw [h3] at hv
    obtain ⟨d, h4, h5⟩ := slot_of hv
    exact ⟨d, child_at h1 h2.2 h4, h5⟩
  have R : ∀ n', Named (mosaicRequests h) n' → (∀ᶠ j in atTop, ∃ z e, BornAt (p.finite j ω) (p.scale j) h m a n' i z e) → RimOK p ω h m S n' := by
    intro n' hn' hb
    have e0 : ∀ᶠ j in atTop, S j = (rimB (p.finite j ω) n').zipIdx := by
      filter_upwards [G, hb] with j ⟨c, z, e, h1, h2, h3⟩ ⟨z', e', h4, c', h5, h6⟩
      cases h1.symm.trans h5
      cases h2.2.symm.trans h4.2
      rw [lb_zip] at h3
      change (slotsOf _ i 6).zipIdx = _
      rw [h3, rimB_eq h6, P505.detachedCaller_disk]
    have hh : Here p ω n' := (trace_pos E hn').mono fun j ⟨c, h1, _⟩ => ⟨c, h1⟩
    refine rim_ok E hn' (e0.mono fun j h1 v hv => by rwa [h1, lb_zip] at hv) (.inl rfl) (.one ((cls E.set n').const 0) (seen_rim E.set hh) ((cls E.set n').const 0) ?_)
    filter_upwards [e0, trace_pos E hn'] with j h1 ⟨c, h2, h3⟩ k d
    have nd : (rimB (p.finite j ω) n').Nodup := by rw [rimB_eq h2]; exact P656.boundary_nodup _ (disk_inj h2 h3)
    rw [h1, rimLen_eq h2, ← P656.boundary_length, ← rimB_eq h2]
    constructor
    · rintro ⟨q, v, e, rfl, rfl, h4, h5⟩
      have h5 := List.mem_zipIdx_iff_getElem?.1 h5
      have h6 := (List.getElem?_eq_some_iff.1 h4).1
      have h7 := (nd.getElem?_inj h6).1 (h4.trans h5.symm)
      exact ⟨by omega, by exact_mod_cast h6, by omega⟩
    · rintro ⟨h4, h5, h6⟩
      obtain ⟨q, rfl⟩ := Int.eq_ofNat_of_zero_le h4
      have h7 : q < (rimB (p.finite j ω) n').length := by exact_mod_cast h5
      exact ⟨q, _, q, rfl, by omega, List.getElem?_eq_getElem h7, List.mem_zipIdx_iff_getElem?.2 (List.getElem?_eq_getElem h7)⟩
  refine ⟨S, above_rim E F hlt hab ?_ fun s hs => born_or_none E hi hj (off.mono fun j ⟨_, _, h⟩ => h) R F hs, .of_forall fun j v => by rw [lb_zip]⟩
  filter_upwards [off] with j ⟨c, h1, h2⟩ v hv
  obtain ⟨d, h3, h4⟩ := h2 v hv
  exact ⟨d, st_sub h1 _ (at_sub _ h3), h4⟩

/-- **All lists read above `b` meet its rim in arcs.** -/
theorem arcs (E : Env p ω h m) (F : Fed h b) {i κ : ℕ} (hs : Sees h b i κ) : Meets p ω h m b i κ := by
  obtain ⟨r, hi, hs⟩ := hs
  have hv := E.set.legal.at hi
  by_cases hc : IsCentral r
  · obtain ⟨t, u, rfl⟩ := hc
    rcases Nat.lt_or_ge κ 2 with hκ | hκ
    · refine meets_chunk hi rfl hκ ?_
      rcases κ with - | - | κ
      · exact root_rim E F (.inl rfl) (blue_rim E hi).1 (blue_rim E hi).2
      · exact root_rim E F (.inr rfl) (red_rim E hi).1 (red_rim E hi).2
      · omega
    · exact meets_none E F fun j => by rw [chunk_read hi rfl, ite_eq_right (not_lt.2 hκ)]
  obtain ⟨hlt, hab⟩ := hs.resolve_left fun h => hc h.1
  have quiet : r.isChunk = false → r.isSweep = false → (r.isJump = true → κ ≠ 6) → Meets p ω h m b i κ := fun h1 h2 h3 => by
    refine meets_none E F fun j => ?_
    rw [slots_at hi]
    unfold reads
    rw [request_eq, h1, h2]
    simp only [Bool.false_eq_true, ite_false]
    split_ifs with h4
    · have h5 : r.isJump = false := by by_contra h5; exact h3 (by simpa using h5) h4
      cases r <;> first | rfl | (cases h2; done) | (cases h1; done) | (cases h5; done)
    · rfl
  cases r with
  | central t u => exact (hc ⟨t, u, rfl⟩).elim
  | fresh a => exact quiet rfl rfl (fun h => by cases h)
  | terminal a t => exact quiet rfl rfl (fun h => by cases h)
  | face a ε =>
    rcases Nat.lt_or_ge κ 2 with hκ | hκ
    · exact meets_ring E F hi rfl hlt hab hκ
    · exact meets_none E F fun j => by rw [chunk_read hi rfl, ite_eq_right (not_lt.2 hκ)]
  | chunk a ε t u =>
    rcases Nat.lt_or_ge κ 2 with hκ | hκ
    · exact meets_ring E F hi rfl hlt hab hκ
    · exact meets_none E F fun j => by rw [chunk_read hi rfl, ite_eq_right (not_lt.2 hκ)]
  | bridge a ε =>
    by_cases hκ : κ = 6
    · subst hκ; exact meets_bridge E F hi hlt hab
    · exact quiet rfl rfl fun _ => hκ
  | sweep a t u =>
    have hm := List.mem_of_getElem? hi
    have G := sweep_states E hi
    have w1 : IsLab (mosaicRequests h) a (.first i) := ⟨_, hi, rfl, .inl rfl⟩
    have w2 : IsLab (mosaicRequests h) a (.last i) := ⟨_, hi, rfl, .inl rfl⟩
    have l1 : Live p ω h m a t := G.mono fun j ⟨c, z, w, h1, h2, h3, _⟩ => ⟨c, z, h1, h2, h3⟩
    have l2 : Live p ω h m a u := G.mono fun j ⟨c, z, w, h1, h2, h3, h4, _⟩ => ⟨c, w, h1, h2, h4⟩
    have v1 : ∀ᶠ j in atTop, vl p ω h m a (.first i) j = stp p ω h m a t j := .of_forall fun j => by rw [vl, P1514.val, firstAt_eq hi]; rfl
    have v2 : ∀ᶠ j in atTop, vl p ω h m a (.last i) j = stp p ω h m a u j := .of_forall fun j => by rw [vl, P1514.val, lastAt_eq hi]; rfl
    match κ with
    | 2 => exact meets_side E F (.sweep_first hm) l1 w1 v1 hlt hab .left (.of_forall fun j z hz => by
        rw [slots_at hi]; exact congrArg (fun o => (Option.map (fun z : PeelState _ => z.frame.sideList .left) o).getD []) hz)
    | 3 => exact meets_side E F (.sweep_first hm) l1 w1 v1 hlt hab .right (.of_forall fun j z hz => by
        rw [slots_at hi]; exact congrArg (fun o => (Option.map (fun z : PeelState _ => z.frame.sideList .right) o).getD []) hz)
    | 4 => exact meets_side E F (.sweep_last hm) l2 w2 v2 hlt hab .left (.of_forall fun j z hz => by
        rw [slots_at hi]; exact congrArg (fun o => (Option.map (fun z : PeelState _ => z.frame.sideList .left) o).getD []) hz)
    | 5 => exact meets_side E F (.sweep_last hm) l2 w2 v2 hlt hab .right (.of_forall fun j z hz => by
        rw [slots_at hi]; exact congrArg (fun o => (Option.map (fun z : PeelState _ => z.frame.sideList .right) o).getD []) hz)
    | 0 => exact meets_none E F fun j => by rw [slots_at hi]; rfl
    | 1 => exact meets_none E F fun j => by rw [slots_at hi]; rfl
    | κ+6 => exact meets_none E F fun j => by rw [slots_at hi]; rfl

end CriticalFK.P1688
#print axioms CriticalFK.P1688.arcs
