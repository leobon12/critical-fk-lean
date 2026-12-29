import CriticalFK.P2122Good
import CriticalFK.P2122Bridge

/-! P2122: the side of a ring follows from the code, for codes with one good chart. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2122
open I01 S08 P872 P865 P873 P1800

variable {c : FiniteChartCode} {x₀ x : PalmSample} {P₀ P : ℝ} {m₀ m : MosaicMarks}

/-- A jump and a sweep of one caller have different steps. -/
theorem jump_sweep (A : Adm x P (reqs c) m) {t j : ℕ} {r s : MosaicRequest} (ht : (reqs c)[t]? = some r) (hj : (reqs c)[j]? = some s)
    (hr : r.isJump = true) (hs : s.isSweep = true) (ha : s.address = r.address) :
    (readMosaicPiece x P (reqs c) m t r).last ≤ (readMosaicPiece x P (reqs c) m j s).first ∨
      (readMosaicPiece x P (reqs c) m j s).last ≤ (readMosaicPiece x P (reqs c) m t r).first := by
  have hne : t ≠ j := by
    rintro rfl; obtain rfl := Option.some.inj (ht.symm.trans hj)
    cases r <;> simp [MosaicRequest.isSweep, MosaicRequest.isJump] at hr hs
  have h := A.separate t r j s ht hj hne
  unfold MosaicPiece.Separate at h
  rw [P865.request_eq, P865.request_eq] at h
  cases s <;> first | (cases hs; done) | skip
  cases r <;> first | (cases hr; done) | skip
  all_goals
    rcases h ha.symm with h | h | h
    · exact .inl h
    · exact .inr h
    · exact absurd h.2.1 (by simp [MosaicRequest.isJump])

theorem ring_last (hx : c.Realized x P m) {t : ℕ} {r : MosaicRequest} (ht : (reqs c)[t]? = some r) (hr : isRing r = true) :
    (readMosaicPiece x P (reqs c) m t r).last = (readMosaicPiece x P (reqs c) m t r).first + 1 := by
  obtain ⟨_, _, _, _, _, -, -, -, -, h, -⟩ := ring_read hr ((adm_of hx.1).valid t r ht)
  exact h

/-- **The piece behind a ring**, the same in all charts. -/
theorem next_code (H : Chart c x₀ P₀ m₀) {t : ℕ} {r : MosaicRequest} (ht : (reqs c)[t]? = some r) (hr : isRing r = true) :
    ∃ i r', (reqs c)[i]? = some r' ∧ r'.address = r.address ∧ (r'.isSweep = true ∨ ∃ a T, r' = .terminal a T) ∧
      ∀ x P m, c.Realized x P m → (readMosaicPiece x P (reqs c) m i r').first = (readMosaicPiece x P (reqs c) m t r).first + 1 := by
  have hj := (ring_jump hr).1
  have hnc := (ring_jump hr).2
  have A₀ := adm_of H.real.1
  have hl := ring_last H.real ht hr
  set l := (readMosaicPiece x₀ P₀ (reqs c) m₀ t r).first with hl0
  -- in the good chart
  obtain ⟨i, r', hi, ha, hk, hf⟩ : ∃ i r', (reqs c)[i]? = some r' ∧ r'.address = r.address ∧ (r'.isSweep = true ∨ ∃ a T, r' = .terminal a T) ∧
      (readMosaicPiece x₀ P₀ (reqs c) m₀ i r').first = l + 1 := by
    obtain ⟨T, hT⟩ := H.fine.closed.1 r.address (by
      refine List.mem_dedup.2 (List.mem_flatMap.2 ⟨r, List.mem_of_getElem? ht, ?_⟩)
      exact P1302.self_ancestor _)
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hT
    have hit : t ≠ i := by
      rintro rfl
      have h := Option.some.inj (ht.symm.trans hi)
      rw [h] at hr; cases hr
    have h1 : l + 1 ≤ (readMosaicPiece x₀ P₀ (reqs c) m₀ i (.terminal r.address T)).first := by
      have h := A₀.separate t r i _ ht hi hit
      unfold MosaicPiece.Separate at h
      rw [P865.request_eq, P865.request_eq] at h
      cases r <;> first | (cases hr; done) | (rw [← hl]; exact h rfl)
    rcases h1.eq_or_lt with h1 | h1
    · exact ⟨i, _, hi, rfl, .inr ⟨_, _, rfl⟩, h1.symm⟩
    · obtain ⟨j, s, hj', ha', hs, q1, q2⟩ := P2121.covered H.fine H.real _ i _ hi (.inr (.inr ⟨_, _, rfl⟩)) rfl h1
      change (readMosaicPiece x₀ P₀ (reqs c) m₀ j s).first ≤ l + 1 at q1
      change l + 1 < (readMosaicPiece x₀ P₀ (reqs c) m₀ j s).last at q2
      have ha' : s.address = r.address := ha'
      rcases hs with hs | hs
      · refine ⟨j, s, hj', ha', .inl hs, ?_⟩
        rcases jump_sweep A₀ ht hj' hj hs ha' with h | h <;> omega
      · -- a jump here has a sweep in front, which contains the ring
        exfalso
        have hs1 := (P865.jump_before hj' hs (A₀.valid j s hj'))
        obtain ⟨q, hq, ⟨t', i', he⟩, hlast⟩ := H.fine.tight _ (P1752.piece_valid H.real hj').2 (by rw [P865.request_eq]; exact hs)
        obtain ⟨j2, hj2, hq'⟩ := P1302.piece_read hq
        rw [he, P865.request_eq] at hj2 hq'
        have h2 := jump_sweep A₀ ht hj2 hj rfl ha'
        rw [← hq', hlast] at h2
        have h3 := (P1959.cnt_last H.real hj2 (.inl rfl) 0 true).1
        change (readMosaicPiece x₀ P₀ (reqs c) m₀ j2 _).first < (readMosaicPiece x₀ P₀ (reqs c) m₀ j2 _).last at h3
        rw [← hq', hlast] at h3
        obtain ⟨d, hd⟩ := P865.caller_of (A₀.valid j s hj') (by cases s <;> first | (cases hs; done) | (rintro ⟨_, _, h⟩; cases h))
        obtain ⟨_, _, -, -, h4, -⟩ := P872.jump_read hd hs rfl (A₀.valid j s hj')
        change (readMosaicPiece x₀ P₀ (reqs c) m₀ j s).last = (readMosaicPiece x₀ P₀ (reqs c) m₀ j s).first + 1 at h4
        rcases h2 with h | h
        · rw [hl] at h; change _ ≤ q.first at h; change q.first < (readMosaicPiece x₀ P₀ (reqs c) m₀ j s).first at h3; omega
        · change (readMosaicPiece x₀ P₀ (reqs c) m₀ j s).first ≤ l at h; omega
  refine ⟨i, r', hi, ha, hk, fun x P m hx => ?_⟩
  rcases P2121.prev H.fine hi (hk.imp id .inr) with h | ⟨j, s, hj', hs, ha', hb⟩
  · have h1 : (readMosaicPiece x₀ P₀ (reqs c) m₀ i r').first = 0 := h _ _ _ H.real
    omega
  have b₀ : (readMosaicPiece x₀ P₀ (reqs c) m₀ j s).last = (readMosaicPiece x₀ P₀ (reqs c) m₀ i r').first := hb _ _ _ H.real
  have b₁ : (readMosaicPiece x P (reqs c) m j s).last = (readMosaicPiece x P (reqs c) m i r').first := hb _ _ _ hx
  have h3 : (readMosaicPiece x₀ P₀ (reqs c) m₀ j s).first < (readMosaicPiece x₀ P₀ (reqs c) m₀ j s).last := (P1959.cnt_last H.real hj' hs 0 true).1
  rcases hs with hs | hs
  · rcases jump_sweep A₀ ht hj' hj hs (ha'.trans ha) with h | h <;> omega
  -- the predecessor is a slice of the same ring
  have hsr : isRing s = true ∧ (readMosaicPiece x₀ P₀ (reqs c) m₀ j s).first = l := by
    obtain ⟨d, hd⟩ := P865.caller_of (A₀.valid j s hj') (by cases s <;> first | (cases hs; done) | (rintro ⟨_, _, h⟩; cases h))
    obtain ⟨e, _, h5, -, h4, -⟩ := P872.jump_read hd hs rfl (A₀.valid j s hj')
    change (readMosaicPiece x₀ P₀ (reqs c) m₀ j s).last = (readMosaicPiece x₀ P₀ (reqs c) m₀ j s).first + 1 at h4
    change (mosaicTrace x₀ s.address)[(readMosaicPiece x₀ P₀ (reqs c) m₀ j s).first]? = some e at h5
    have h6 : (readMosaicPiece x₀ P₀ (reqs c) m₀ j s).first = l := by omega
    refine ⟨?_, h6⟩
    by_contra hn
    obtain ⟨a, κ, rfl⟩ : ∃ a κ, s = .bridge a κ := by cases s <;> simp_all [isRing, MosaicRequest.isJump]
    obtain ⟨e2, _, _, h7, h8, -⟩ := bridge_kind (A₀.valid j _ hj')
    obtain ⟨_, e3, _, _, _, -, h9, -, -, -, h10, -⟩ := ring_read hr (A₀.valid t r ht)
    obtain ⟨_, e4, -, h11, -, h12⟩ := P865.jump_before hj' rfl (A₀.valid j _ hj')
    rw [h12] at h7
    obtain rfl : e4 = e2 := by simpa using h7
    rw [h6, show (MosaicRequest.bridge a κ).address = r.address from ha'.trans ha] at h11
    cases h11.symm.trans h9
    rw [h8] at h10; cases h10
  have hmem : j ∈ P2123.ringOf x₀ P₀ m₀ (reqs c) r.address t := Finset.mem_filter.2 ⟨mem_rings.2 ⟨s, hj', hsr.1, ha'.trans ha⟩, by
    rw [firstAt_eq hj', firstAt_eq ht]; exact hsr.2⟩
  rw [← P2123.ring_code H.nice.adm H.nice.sit H.dist H.real.1.1.2.2 (adm_of hx.1) hx.1.1.2.2 (mem_rings.2 ⟨r, ht, hr, rfl⟩)] at hmem
  have h7 := (Finset.mem_filter.1 hmem).2
  rw [firstAt_eq hj', firstAt_eq ht] at h7
  rw [← b₁, ring_last hx hj' hsr.1, h7]

/-- **The first slice of a ring**, the same in all charts. -/
theorem first_code (H : Chart c x₀ P₀ m₀) {t : ℕ} {r : MosaicRequest} (ht : (reqs c)[t]? = some r) (hr : isRing r = true) :
    ∃ j s, (reqs c)[j]? = some s ∧ isRing s = true ∧ s.address = r.address ∧ P2123.beg s = .start ∧
      ∀ x P m, c.Realized x P m → firstAt x P m (reqs c) j = firstAt x P m (reqs c) t := by
  have A₀ := adm_of H.real.1
  have h0 : t ∈ rings (reqs c) r.address := mem_rings.2 ⟨r, ht, hr, rfl⟩
  obtain ⟨hC, -⟩ := P2123.good_closed A₀ H.nice.sit H.dist H.real.1.1.2.2 h0
  -- the slice with the least first base
  obtain ⟨j, hj, hmin⟩ := Finset.exists_min_image (P2123.ringOf x₀ P₀ m₀ (reqs c) r.address t)
    (fun i => ((pieceAt x₀ P₀ m₀ (reqs c) i).map (·.outerStart)).getD 0) ⟨t, Finset.mem_filter.2 ⟨h0, rfl⟩⟩
  obtain ⟨s, hs, hg, ha⟩ := mem_rings.1 (Finset.mem_filter.1 hj).1
  refine ⟨j, s, hs, hg, ha, ?_, fun x P m hx => ?_⟩
  · rcases hC.prev j hj s hs with h | ⟨i, hi, s', hs', hg', ha', h⟩
    · exact h
    exfalso
    have h1 := hmin i hi
    simp only [pieceAt, hs, hs', Option.map_some, Option.getD_some] at h1
    have same : firstAt x₀ P₀ m₀ (reqs c) i = firstAt x₀ P₀ m₀ (reqs c) j := (Finset.mem_filter.1 hi).2.trans (Finset.mem_filter.1 hj).2.symm
    obtain ⟨_, e, _, side, runs, -, he, -, -, -, hst, -⟩ := ring_read hg (A₀.valid j s hs)
    rw [← firstAt_eq hs, ha] at he
    obtain ⟨u, hu, -, -, -, o1, -, o, -⟩ := P2123.slice_read A₀ (i0 := j) he hst (Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hj).1, rfl⟩)
    obtain ⟨u', hu', -, -, -, -, o2, o', -⟩ := P2123.slice_read A₀ (i0 := j) he hst (Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hi).1, same⟩)
    obtain rfl := Option.some.inj (hs.symm.trans hu)
    obtain rfl := Option.some.inj (hs'.symm.trans hu')
    change (readMosaicPiece x₀ P₀ (reqs c) m₀ j s).outerStart < _ at o
    change (readMosaicPiece x₀ P₀ (reqs c) m₀ i s').outerStart < (readMosaicPiece x₀ P₀ (reqs c) m₀ i s').outerStop at o'
    change (readMosaicPiece x₀ P₀ (reqs c) m₀ j s).outerStart = _ at o1
    change (readMosaicPiece x₀ P₀ (reqs c) m₀ i s').outerStop = _ at o2
    rw [h, ← o1] at o2
    omega
  · rw [← P2123.ring_code H.nice.adm H.nice.sit H.dist H.real.1.1.2.2 (adm_of hx.1) hx.1.1.2.2 h0] at hj
    exact (Finset.mem_filter.1 hj).2

/-- The piece after a jump begins with the active slot after the jump (`P1800.next_head`, for any name of the step). -/
theorem next_head (hx : c.Realized x P m) {k i : ℕ} {r r' : MosaicRequest} (ha : r'.address = r.address)
    (hi : (reqs c)[i]? = some r') (hs : r'.isSweep = true ∨ ∃ a T, r' = .terminal a T)
    (hf : (readMosaicPiece x P (reqs c) m i r').first = (readMosaicPiece x P (reqs c) m k r).first + 1) {e}
    (he : (mosaicTrace x r.address)[(readMosaicPiece x P (reqs c) m k r).first]? = some e) :
    (labels x P c.key.requests m (i, false, 0)).head? = some e.after.frame.active := by
  have A : Adm x P (reqs c) m := adm_of hx.1
  obtain ⟨cn, hcn⟩ := P1118.caller_of_trace he
  obtain ⟨-, -, -, -, -, hw⟩ := step_data hcn he
  rw [← hf] at hw
  have hs : (∃ a t u, r' = .sweep a t u) ∨ ∃ a T, r' = .terminal a T := by
    rcases hs with hs | hs
    · cases r' <;> first | exact .inl ⟨_, _, _, rfl⟩ | cases hs
    · exact .inr hs
  rcases hs with ⟨a, t, u, rfl⟩ | ⟨a, t, rfl⟩
  · obtain rfl : a = r.address := ha
    have hstep : requestStep x P (reqs c) m r.address t = (readMosaicPiece x P (reqs c) m k r).first + 1 := hf
    change mosaicState x r.address (requestStep x P (reqs c) m r.address t) = _ at hw
    have hv := A.valid i _ hi
    obtain ⟨w, hw2⟩ := Option.isSome_iff_exists.1 hv.2.2.1
    have hlt : requestStep x P (reqs c) m r.address t < requestStep x P (reqs c) m r.address u := hv.2.2.2.2.2.1
    have hw2' : mosaicState x r.address (requestStep x P (reqs c) m r.address u) = some w := hw2
    have hlen := P1374.state_length (by rw [hw2']; rfl)
    obtain ⟨e', he'⟩ : ∃ e', (mosaicTrace x r.address)[requestStep x P (reqs c) m r.address t]? = some e' :=
      ⟨_, List.getElem?_eq_getElem (by omega)⟩
    obtain ⟨z', hz', hpe, -, hsp, hs'⟩ := step_data hcn he'
    cases hw.symm.trans hz'
    have hact : e.after.frame.active ∈ e.after.disk.boundary := (P1647.mem_boundary hpe.1).2 (.inl rfl)
    have hout : e.after.frame.active ∉ w.disk.boundary := fun h => by
      have h1 := P866.slot_between hcn (Nat.le_succ _) hlt hw hs' hw2' hact h
      obtain ⟨d, hd, h2⟩ := boundary_dart h1
      exact hsp.slot d (.inr hd) h2
    rw [labels, P1648.port_read (x := x) (P := P) (m := m) (h := c.key.requests) hi]
    simp only [Bool.false_eq_true, ite_false, MosaicPiece.inputs, request_eq]
    rw [show (readMosaicPiece x P (mosaicRequests c.key.requests) m i (.sweep r.address t u)).before = some e.after from hw,
      show (readMosaicPiece x P (mosaicRequests c.key.requests) m i (.sweep r.address t u)).after = some w from hw2]
    simp only [PeelState.freshSides, List.map_cons, List.map_nil, List.getElem?_cons_zero, Option.getD_some, sideLabels, List.zipIdx_cons]
    rw [List.filter_cons_of_pos (by simpa using hout)]; rfl
  · obtain rfl : a = r.address := ha
    have h1 : (readMosaicPiece x P (mosaicRequests c.key.requests) m i (.terminal r.address t)).last ≠ 0 := by
      have : (readMosaicPiece x P (reqs c) m i (.terminal r.address t)).last = (readMosaicPiece x P (reqs c) m i (.terminal r.address t)).first := rfl
      rw [show readMosaicPiece x P (mosaicRequests c.key.requests) m i (.terminal r.address t) = readMosaicPiece x P (reqs c) m i (.terminal r.address t) from rfl, this, hf]
      omega
    rw [labels, P1648.port_read (x := x) (P := P) (m := m) (h := c.key.requests) hi]
    simp only [Bool.false_eq_true, ite_false, MosaicPiece.inputs, request_eq]
    rw [show (readMosaicPiece x P (mosaicRequests c.key.requests) m i (.terminal r.address t)).after = some e.after from hw]
    simp only [h1, false_and, ite_false, List.getElem?_cons_zero, Option.getD_some, List.cons_append, List.zipIdx_cons, List.map_cons, List.head?_cons]

/-- `P1800.outer_of` for every first slice. -/
theorem outer_of {h : ℕ} (A : Adm x P (mosaicRequests h) m) {j : ℕ} {r : MosaicRequest} (hj : (mosaicRequests h)[j]? = some r)
    (hr : isRing r = true) (hb : P2123.beg r = .start) :
    ∃ (e : PeelEvent (ST1.representative x.2.1.1.1)) (s : F14.Side) (runs : List ℕ) (ρ : ℕ), (mosaicTrace x r.address)[(readMosaicPiece x P (mosaicRequests h) m j r).first]? = some e ∧
      e.step = .face s runs ∧
      Outer x (labels x P h m (j, true, 0)) s runs.length ⌊(runs.length : ℝ) * mosaicTime m (P2123.fin r)⌋₊ e.after.disk.boundary ρ e.after.frame.active := by
  have hv := A.valid j _ hj
  obtain ⟨z, e, s, runs, hjmp, hd, hs, h1, h2, ⟨ρ, h3, h4⟩, -⟩ := P1648.face_read hj hr hv
  obtain ⟨cn, hcn⟩ := P1118.caller_of_trace hjmp.2
  have hf : requestStep x P (mosaicRequests h) m r.address (.beforeJump j) = (readMosaicPiece x P (mosaicRequests h) m j r).first := by
    rw [← firstAt_eq hj]
    simp [requestStep, show designatedStep x P (mosaicRequests h) m r.address j = _ from (jump_step hj (ring_jump hr).1 hv).1]
  obtain ⟨hz, he⟩ : mosaicState x r.address (requestStep x P (mosaicRequests h) m r.address (.beforeJump j)) = some z ∧
    (mosaicTrace x r.address)[requestStep x P (mosaicRequests h) m r.address (.beforeJump j)]? = some e := hjmp
  obtain ⟨z', hz', hpe, -⟩ := step_data hcn he
  cases hz.symm.trans hz'
  have hF := P1172.event_face hpe hs
  have hp := P656.valid_perimeter hpe.1
  simp only [S08.SideLengths.perimeter] at hp
  have h0 : ⌊(runs.length : ℝ) * (P1514.cuts m r).1⌋₊ = 0 := by simp [P2123.cuts_eq r hr, hb, mosaicTime]
  rw [h0] at h1
  rw [P2123.cuts_eq r hr] at h1 h2 h4 h0
  refine ⟨e, s, runs, ρ, hf ▸ he, hs, h1, h2, ?_, P656.boundary_nodup _ hpe.2.1.1, h3, fun h => ((P1646.Gap5_of.2 x r.address _ z e s runs hz he hs).2.2 h), ?_⟩
  · rw [P656.boundary_length]
    have := hF.2.2.1; omega
  · simp only [h0, Nat.sub_zero] at h4
    rw [labels, h4]
    refine (filter_fst _ fun v => decide (v ∈ e.after.disk.boundary)).trans ?_
    rw [List.zipIdx_map_fst]
    congr 1
    split_ifs <;> rfl

/-- **The side of a ring follows from the code.** -/
theorem ring_side (H : Chart c x₀ P₀ m₀) {t : ℕ} {r : MosaicRequest} (ht : (reqs c)[t]? = some r) (hr : isRing r = true) :
    ∃ s : F14.Side, ∀ x P m, c.Realized x P m → ∀ e, (mosaicTrace x r.address)[(readMosaicPiece x P (reqs c) m t r).first]? = some e → e.step.side = s := by
  obtain ⟨i, r', hi, ha, hk, hf⟩ := next_code H ht hr
  obtain ⟨j, s, hj, hg, ha', hb, hfj⟩ := first_code H ht hr
  have hf' : ∀ {x P m}, c.Realized x P m → (readMosaicPiece x P (reqs c) m j s).first = (readMosaicPiece x P (reqs c) m t r).first := fun {x P m} hx => by
    have := hfj x P m hx; rwa [firstAt_eq hj, firstAt_eq ht] at this
  have wide : ∀ {x P m}, c.Realized x P m → Wide (rowAt x P c.key.requests m (j, true, 0)) := fun {x P m} hx => by
    rw [rows_same hx H.real (port_mem (jump_index hj) true (.inl rfl))]
    obtain ⟨e, s', runs, ρ, g1, g2, O⟩ := outer_of (adm_of H.real.1) hj hg hb
    obtain ⟨y, hy, z, hz, hne⟩ := O.two (H.long j s hj hg hb e s' runs (by rw [firstAt_eq hj]; exact g1) g2)
    exact wide_nodup (labels_mem (port_mem (jump_index hj) true (.inl rfl))) O.nd hy hz hne
  have key : ∀ {x P m} {e : PeelEvent (ST1.representative x.2.1.1.1)}, c.Realized x P m → (mosaicTrace x r.address)[(readMosaicPiece x P (reqs c) m t r).first]? = some e →
      (SameHead (rowAt x P c.key.requests m (j, true, 0)) (rowAt x P c.key.requests m (i, false, 0)) ↔ e.step.side = .left) := by
    intro x P m e hx he
    obtain ⟨e', s', runs, ρ, h1, h2, O⟩ := outer_of (adm_of hx.1) hj hg hb
    rw [hf' hx, ha'] at h1
    cases he.symm.trans h1
    have hh := next_head hx ha hi hk (hf x P m hx) he
    have m1 : labels x P c.key.requests m (j, true, 0) ∈ allLabels x P c.key.requests m := labels_mem (port_mem (jump_index hj) true (.inl rfl))
    have m2 : labels x P c.key.requests m (i, false, 0) ∈ allLabels x P c.key.requests m := labels_mem (port_mem (jump_index hi) false (.inl rfl))
    obtain ⟨y, z, h3, h4, h5⟩ := wide_out m1 (wide hx)
    rw [rowAt, rowAt, same_head m1 m2 h3 hh, O.head h3 h4 h5, h2]; rfl
  refine ⟨if SameHead (rowAt x₀ P₀ c.key.requests m₀ (j, true, 0)) (rowAt x₀ P₀ c.key.requests m₀ (i, false, 0)) then .left else .right, fun x P m hx e he => ?_⟩
  have h := key hx he
  rw [rows_same hx H.real (port_mem (jump_index hj) true (.inl rfl)), rows_same hx H.real (port_mem (jump_index hi) false (.inl rfl))] at h
  split_ifs with h1
  · exact h.1 h1
  · have h2 : e.step.side ≠ .left := fun h3 => h1 (h.2 h3)
    cases h4 : e.step.side
    · exact absurd h4 h2
    · rfl

end CriticalFK.P2122
