import CriticalFK.P2158Entry

/-! P2158 (`P2119.Gap5`), pieces of two maps which are a `P2119.Pair`: a terminal gives corresponding entries with the same sign, a sweep
gives corresponding entries, in the same number and with the same perimeters. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2158
open I01 S08 S03 P2119
open P1302 (callers readsTarget stopStep childStep entered)
open P1984 (Kin Img Carries Alike Uses)
open P1980 (mapF)

variable {c : FiniteChartCode} {P : ℝ} {m : MosaicMarks} {N : ℕ} {x y : PalmSample} {φ : Equiv.Perm ℕ} {a : S12.Address}

/-- The piece of the request number i. -/
abbrev pcs (c : FiniteChartCode) (P : ℝ) (m : MosaicMarks) (x : PalmSample) (i : ℕ) (r : MosaicRequest) : MosaicPiece x :=
  readMosaicPiece x P (mosaicRequests c.key.requests) m i r

theorem piece_get (i : ℕ) : (finiteMosaicPieces x P c.key.requests m)[i]? = ((mosaicRequests c.key.requests)[i]?).map fun r => pcs c P m x i r := by
  rw [P865.pieces_get]; rfl

theorem last_stop {i : ℕ} {r : MosaicRequest} (hi : (mosaicRequests c.key.requests)[i]? = some r) : (pcs c P m x i r).last ≤ stopStep c x P m r.address := by
  refine P1302.le_foldr_max (List.mem_append_left _ (List.mem_map.2 ⟨pcs c P m x i r, List.mem_filter.2 ⟨?_, ?_⟩, rfl⟩))
  · exact List.mem_of_getElem? (i := i) (by rw [piece_get, hi]; rfl)
  · simp [pcs, P873.read_request]

theorem address_caller {i : ℕ} {r : MosaicRequest} (hi : (mosaicRequests c.key.requests)[i]? = some r) : r.address ∈ callers c :=
  P1596.mem_callers.2 ⟨r, List.mem_of_getElem? hi, P1302.self_ancestor _⟩

theorem rim_map (w : SlotFrame) (φ : ℕ → ℕ) : P656.frameRim (mapF φ w) = (P656.frameRim w).map φ := by
  simp [P656.frameRim, mapF]

/-- A caller which is not fresh starts at the root of its disk. -/
theorem start_rim {d} (hd : mosaicCaller x a = some d) (hf : d.fresh = false) (hp : 0 < d.disk.filling.1) {z} (hz : mosaicState x a 0 = some z) :
    z.pointedDisk.boundary = d.disk.boundary := by
  have hs := P1345.source_old a hd hf
  simp only [mosaicState, hd, Option.bind_eq_bind, Option.bind_some, ite_true, Option.some.injEq] at hz
  subst hz
  have hb : 0 < d.disk.boundary.length := by rw [P656.boundary_length]; exact hp
  unfold PeelState.pointedDisk
  dsimp only
  rw [hs, P1598.frame_active _ hb]
  have h0 : d.disk.boundary.idxOf (d.disk.boundary[0]?.getD 0) = 0 := by
    cases h : d.disk.boundary with
    | nil => simp [h] at hb
    | cons u l => simp
  rw [h0]
  obtain ⟨E, r, h1, h2⟩ := P1291.rerootAt_root d.disk hp
  rw [h1, P656.atRoot_boundary _ h2, List.rotate_zero]

/-- The entry of a terminal. -/
theorem term_eq {i : ℕ} {t : MosaicTime} {d z} (hd : mosaicCaller x a = some d) (hz : mosaicState x a (pcs c P m x i (.terminal a t)).last = some z) :
    terminalEntry x (pcs c P m x i (.terminal a t)) = if (pcs c P m x i (.terminal a t)).last = 0 ∧ d.fresh = true then some d else
      some ⟨z.pointedDisk, d.poolKey, d.originalRim, d.eligible.filter (· ∈ z.pointedDisk.boundary), 0, false, false⟩ := by
  have h1 : (pcs c P m x i (.terminal a t)).after = some z := hz
  have h2 : (pcs c P m x i (.terminal a t)).request = .terminal a t := rfl
  unfold terminalEntry MosaicPiece.terminalCell
  rw [h1, h2]
  simp only [MosaicRequest.address, hd, Option.bind_eq_bind, Option.bind_some, Option.map_some, Option.getD_some]
  split_ifs <;> rfl

variable (T : Two c P m N x y φ)
include T

/-- **The entry of a terminal.** -/
theorem Two.term {i : ℕ} {t : MosaicTime} (hi : (mosaicRequests c.key.requests)[i]? = some (.terminal a t)) :
    Same N φ (terminalEntry x (pcs c P m x i (.terminal a t))) (terminalEntry y (pcs c P m y i (.terminal a t))) := by
  have ha : a ∈ callers c := address_caller hi
  obtain ⟨d, d', hd, hd', I⟩ := T.both ha
  have hl : (pcs c P m y i (.terminal a t)).last = (pcs c P m x i (.terminal a t)).last := (T.pair.place i _ hi).2.1
  have hle : (pcs c P m x i (.terminal a t)).last ≤ stopStep c x P m a := last_stop hi
  have hp := size_pos T.gx ha hd
  obtain ⟨z, hz⟩ : ∃ z, mosaicState x a (pcs c P m x i (.terminal a t)).last = some z := by
    obtain ⟨z, hz, -⟩ := (P865.adm_of T.gx.1.1).alive i a t hi; exact ⟨z, hz⟩
  obtain ⟨z', hz'⟩ : ∃ z, mosaicState y a (pcs c P m y i (.terminal a t)).last = some z := by
    obtain ⟨z, hz, -⟩ := (P865.adm_of T.gy.1.1).alive i a t hi; exact ⟨z, hz⟩
  rw [term_eq hd hz, term_eq hd' hz']
  rw [hl] at hz' ⊢
  rw [I.fresh]
  generalize (pcs c P m x i (.terminal a t)).last = L at hz hz' hle
  by_cases h0 : L = 0 ∧ d.fresh = true
  · rw [ite_eq_left h0, ite_eq_left h0]
    obtain ⟨s1, s2⟩ := T.sign ha hd hd'
    exact .inr ⟨d, d', rfl, rfl, I.rim, I.fresh, s1, s2, fun h => by rw [h0.2] at h; cases h⟩
  · rw [ite_eq_right h0, ite_eq_right h0]
    have hu : Uses c x a := by
      rcases Nat.eq_zero_or_pos L with h1 | h1
      · refine .inr fun h => h0 ⟨h1, ?_⟩
        rw [← P1920.freshAt_eq hd]; exact (birth_iff T.gx ha).2 h
      · exact .inl (step_reads T.gx (by omega))
    have htg := T.entry_at ha hu I
    refine .inr ⟨_, _, rfl, rfl, ?_, rfl, rfl, rfl, fun _ => htg⟩
    change z'.pointedDisk.boundary = z.pointedDisk.boundary.map φ
    rcases Nat.eq_zero_or_pos L with h1 | h1
    · subst h1
      have hf : d.fresh = false := by simpa using h0
      rw [start_rim hd hf hp hz, start_rim hd' (I.fresh.trans hf) (size_pos T.gy ha hd') hz', I.rim]
    · obtain ⟨w, w', hw, hw', hf⟩ := T.pair.kin.frames T.car ha hu hle
      cases hz.symm.trans hw
      cases hz'.symm.trans hw'
      rw [(P1694.pointed_rim (P1683.state_valid hd hz (.inl h1))).1, (P1694.pointed_rim (P1683.state_valid hd' hz' (.inl h1))).1, hf, rim_map]

/-- The two sign bits of a terminal. -/
theorem Two.term_sign {i : ℕ} {t : MosaicTime} (hi : (mosaicRequests c.key.requests)[i]? = some (.terminal a t)) :
    terminalSign y (pcs c P m y i (.terminal a t)) = terminalSign x (pcs c P m x i (.terminal a t)) := by
  have ha : a ∈ callers c := address_caller hi
  obtain ⟨d, d', hd, hd', -⟩ := T.both ha
  obtain ⟨s1, s2⟩ := T.sign ha hd hd'
  change ((mosaicCaller y a).map fun c => (c.positive, callerDirection y.2.1 c)) = (mosaicCaller x a).map fun c => (c.positive, callerDirection x.2.1 c)
  rw [hd, hd', Option.map_some, Option.map_some, s1, s2]

/-- **The events of a sweep.** -/
theorem Two.events {i : ℕ} {t u : MosaicTime} (hi : (mosaicRequests c.key.requests)[i]? = some (.sweep a t u)) (k : ℕ) :
    ((pcs c P m x i (.sweep a t u)).events[k]? = none ∧ (pcs c P m y i (.sweep a t u)).events[k]? = none) ∨
    ∃ d d' e e', mosaicCaller x a = some d ∧ mosaicCaller y a = some d' ∧ (pcs c P m x i (.sweep a t u)).events[k]? = some e ∧
      (pcs c P m y i (.sweep a t u)).events[k]? = some e' ∧ Rel N φ (detachedCaller x.2.1 d e) (detachedCaller y.2.1 d' e') := by
  have ha : a ∈ callers c := address_caller hi
  obtain ⟨d, d', hd, hd', -⟩ := T.both ha
  obtain ⟨hf, hl, -⟩ := T.pair.place i _ hi
  have hle : (pcs c P m x i (.sweep a t u)).last ≤ stopStep c x P m a := last_stop hi
  have hx : (pcs c P m x i (.sweep a t u)).events = ((mosaicTrace x a).drop (pcs c P m x i (.sweep a t u)).first).take
    ((pcs c P m x i (.sweep a t u)).last - (pcs c P m x i (.sweep a t u)).first) := rfl
  have hy : (pcs c P m y i (.sweep a t u)).events = ((mosaicTrace y a).drop (pcs c P m x i (.sweep a t u)).first).take
      ((pcs c P m x i (.sweep a t u)).last - (pcs c P m x i (.sweep a t u)).first) := by
    rw [← hf, ← hl]; rfl
  rw [hx, hy]
  generalize (pcs c P m x i (.sweep a t u)).first = l at *
  generalize (pcs c P m x i (.sweep a t u)).last = r at *
  by_cases hk : k < r - l
  · obtain ⟨e, e', he, he', -⟩ := T.step ha (t := l + k) (by omega)
    refine .inr ⟨d, d', e, e', hd, hd', ?_, ?_, T.child ha (by omega) hd hd' he he'⟩
    · rw [List.getElem?_take_of_lt hk, List.getElem?_drop, he]
    · rw [List.getElem?_take_of_lt hk, List.getElem?_drop, he']
  · exact .inl ⟨List.getElem?_eq_none (by rw [List.length_take]; omega), List.getElem?_eq_none (by rw [List.length_take]; omega)⟩

/-- **The entries of a sweep.** -/
theorem Two.sweep {i : ℕ} {t u : MosaicTime} (hi : (mosaicRequests c.key.requests)[i]? = some (.sweep a t u)) (k : ℕ) :
    Same N φ (sweepEntry x (pcs c P m x i (.sweep a t u)) k) (sweepEntry y (pcs c P m y i (.sweep a t u)) k) := by
  have g : ∀ z : PalmSample, sweepEntry z (pcs c P m z i (.sweep a t u)) k =
      (mosaicCaller z a).bind fun d => ((pcs c P m z i (.sweep a t u)).events[k]?).bind fun e => some (detachedCaller z.2.1 d e) := fun _ => rfl
  rw [g, g]
  rcases T.events hi k with ⟨h1, h2⟩ | ⟨d, d', e, e', hd, hd', h1, h2, R⟩
  · rw [h1, h2]
    exact .inl ⟨by cases mosaicCaller x a <;> rfl, by cases mosaicCaller y a <;> rfl⟩
  · rw [h1, h2, hd, hd']
    exact .inr ⟨_, _, rfl, rfl, R⟩

/-- The perimeters of the disks which a sweep cuts off. -/
theorem Two.sizes {i : ℕ} {t u : MosaicTime} (hi : (mosaicRequests c.key.requests)[i]? = some (.sweep a t u)) :
    (pcs c P m y i (.sweep a t u)).events.map (·.child.filling.1) = (pcs c P m x i (.sweep a t u)).events.map (·.child.filling.1) := by
  refine List.ext_getElem? fun k => ?_
  rw [List.getElem?_map, List.getElem?_map]
  rcases T.events hi k with ⟨h1, h2⟩ | ⟨d, d', e, e', -, -, h1, h2, R⟩
  · rw [h1, h2]; rfl
  · have := R.size
    rw [P505.detachedCaller_disk, P505.detachedCaller_disk] at this
    rw [h1, h2, Option.map_some, Option.map_some, this]

end CriticalFK.P2158
