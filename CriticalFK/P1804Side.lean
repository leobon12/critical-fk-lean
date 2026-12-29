import CriticalFK.P1804Start

/-! P1804: where a new slot stands on the side of its caller just after the piece which makes it (`outer_slot` for a slice, `sweep_slot`), and
where it stands on the rim of the bridge child which takes it off (`bridge_slot`). One sample. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1804
open I01 S08 S03 P799 P873 P872 P866 P1649 P1514
open P865 hiding reqs
open P965 (arc innerBefore)
open P965 (sideLen)

variable {x : PalmSample} {P : ℝ} {m : MosaicMarks} {n a : S12.Address} {h : ℕ}

theorem rim_nodup {d} (hd : mosaicCaller x a = some d) : d.disk.boundary.Nodup := by
  obtain ⟨w, hw, he⟩ := P1648.zero_state hd
  have := P656.boundary_nodup _ (P1118.state_fit hw).injective
  rwa [he] at this

theorem rimPos_eq {p v : ℕ} (h : Rim x a p v) : rimPos x a v = p := by
  obtain ⟨d, hd, h⟩ := h
  obtain ⟨h1, h2⟩ := List.getElem?_eq_some_iff.1 h
  rw [rimPos, rim_eq hd, ← h2, (rim_nodup hd).idxOf_getElem]

/-- **A slot which a bridge hands to its child.** -/
theorem bridge_slot (H : Alive x n) {s T v : ℕ} (hT : Bd x n T v) (hv : v ∈ rim x (child n s)) (hle : T ≤ birthStep x n s) :
    ∃ e σ, ∃ k g : ℕ, (mosaicTrace x n)[birthStep x n s]? = some e ∧ e.step = .bridge σ k ∧ P1649.On x n T σ g v ∧
      rimPos x (child n s) v = if σ = .left then (sideLen x n (birthStep x n s) σ : ℤ) - 1 - g else (g : ℤ) - sideLen x n (birthStep x n s) σ + k := by
  obtain ⟨d, hd, hm⟩ := caller_of_rim hv
  obtain ⟨d1, h1, h2⟩ := P1647.slot_of hm
  have hL : Lies x (child n s) v := ⟨d1, by rwa [nameDarts_eq hd], h2⟩
  obtain ⟨e, he, -, h4, h5⟩ := child_rel H ⟨d, hd⟩
  obtain ⟨p, hp⟩ := List.mem_iff_getElem?.1 hm
  have hR : Rim x (child n s) p v := ⟨d, hd, hp⟩
  cases hs : e.step with
  | face σ r => exact (h4 σ r hs T v hL hT).elim
  | bridge σ k =>
    obtain ⟨k1, -, -, k2⟩ := h5 σ k hs
    obtain ⟨k3, w, hw, k4⟩ := (k2 p v).1 hR
    obtain ⟨z, hz, hzv⟩ := hT
    obtain ⟨c, hc⟩ := H.1
    obtain ⟨a1, a2⟩ := side_old hc H.2 hle hz hw k4
    refine ⟨e, σ, k, _, he, hs, ⟨z, hz, a2 (a1.1 hzv)⟩, ?_⟩
    rw [rimPos_eq hR]
    have hlen := P1649.sideLen_eq hw σ
    split_ifs with hσ <;> push_cast [Nat.cast_sub] <;> omega

/-- **A slot made by a sweep.** -/
theorem sweep_slot {i t u y v δ} (hi : (mosaicRequests h)[i]? = some (.sweep n t u))
    (hv : (readMosaicPiece x P (mosaicRequests h) m i (.sweep n t u)).Valid P (mosaicRequests h) m) (hy : y = 0 ∨ y = 1)
    (hs : (v, δ) ∈ chartInterface x P h m (i, true, y)) :
    Alive x n ∧ ∃ z w, mosaicState x n (readMosaicPiece x P (mosaicRequests h) m i (.sweep n t u)).first = some z ∧
      mosaicState x n (readMosaicPiece x P (mosaicRequests h) m i (.sweep n t u)).last = some w ∧
      (readMosaicPiece x P (mosaicRequests h) m i (.sweep n t u)).after = some w ∧
      (readMosaicPiece x P (mosaicRequests h) m i (.sweep n t u)).first ≤ (readMosaicPiece x P (mosaicRequests h) m i (.sweep n t u)).last ∧
      v ∉ z.disk.boundary ∧ v ∈ w.disk.boundary ∧
      ∀ σ g, P1649.On x n (readMosaicPiece x P (mosaicRequests h) m i (.sweep n t u)).last σ g v →
        σ = (if y = 0 then .left else .right) ∧
          (g : ℤ) = sideLen x n (readMosaicPiece x P (mosaicRequests h) m i (.sweep n t u)).last σ - δ := by
  obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 hv.2.1
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 hv.2.2.1
  have s1 : mosaicState x n (readMosaicPiece x P (mosaicRequests h) m i (.sweep n t u)).first = some z := hz
  have s2 : mosaicState x n (readMosaicPiece x P (mosaicRequests h) m i (.sweep n t u)).last = some w := hw
  have hlt : (readMosaicPiece x P (mosaicRequests h) m i (.sweep n t u)).first < (readMosaicPiece x P (mosaicRequests h) m i (.sweep n t u)).last :=
    hv.2.2.2.2.2.1
  have H : Alive x n := by
    have h3 : (((mosaicTrace x n).drop (readMosaicPiece x P (mosaicRequests h) m i (.sweep n t u)).first).take
      ((readMosaicPiece x P (mosaicRequests h) m i (.sweep n t u)).last - (readMosaicPiece x P (mosaicRequests h) m i (.sweep n t u)).first)).length =
      (readMosaicPiece x P (mosaicRequests h) m i (.sweep n t u)).last - (readMosaicPiece x P (mosaicRequests h) m i (.sweep n t u)).first := hv.2.2.2.2.2.2
    rw [List.length_take, List.length_drop] at h3
    exact alive_of (List.getElem?_eq_getElem (show (readMosaicPiece x P (mosaicRequests h) m i (.sweep n t u)).first < _ by omega))
  rw [P1648.port_read hi] at hs
  have ho : (readMosaicPiece x P (mosaicRequests h) m i (.sweep n t u)).outputs = w.freshSides z.disk.boundary := by
    simp only [MosaicPiece.outputs, request_eq, hz, hw]
  simp only [ite_true, ho] at hs
  have hs' : (v, δ) ∈ sideLabels w.frame (if y = 0 then .left else .right) ∧ v ∉ z.disk.boundary := by
    rcases hy with rfl | rfl
    · have h1 : (v, δ) ∈ (sideLabels w.frame .left).filter (fun a => a.1 ∉ z.disk.boundary) := hs
      have := List.mem_filter.1 h1
      exact ⟨this.1, of_decide_eq_true this.2⟩
    · have h1 : (v, δ) ∈ (sideLabels w.frame .right).filter (fun a => a.1 ∉ z.disk.boundary) := hs
      have := List.mem_filter.1 h1
      exact ⟨this.1, of_decide_eq_true this.2⟩
  obtain ⟨h1, h2⟩ := hs'
  have hwv := H.valid s2
  refine ⟨H, z, w, s1, s2, hw, hlt.le, h2, ?_, fun σ g hO => ?_⟩
  · rcases P1649.mem_sideLabels.1 h1 with ⟨-, rfl⟩ | ⟨g, -, h3⟩
    · exact (P1649.mem_boundary hwv).2 (.inl rfl)
    · exact (P1649.mem_boundary hwv).2 (.inr (.inr ⟨_, g, h3⟩))
  · rcases P1649.mem_sideLabels.1 h1 with ⟨-, h3⟩ | ⟨g', h3, h4⟩
    · exact (hO.not_a H ⟨w, s2, h3.symm⟩).elim
    · obtain ⟨rfl, rfl⟩ := hO.uniq H ⟨w, s2, h4⟩
      refine ⟨rfl, ?_⟩
      rw [P1649.sideLen_eq s2]; omega

/-- **A slot on the outer side of a slice of a ring.** -/
theorem outer_slot {i r v δ} (hi : (mosaicRequests h)[i]? = some r) (hr : isRing r = true)
    (hv : (readMosaicPiece x P (mosaicRequests h) m i r).Valid P (mosaicRequests h) m) (hs : (v, δ) ∈ chartInterface x P h m (i, true, 0)) :
    Alive x r.address ∧ ∃ z e s runs, mosaicState x r.address (firstAt x P m (mosaicRequests h) i) = some z ∧
      (mosaicTrace x r.address)[firstAt x P m (mosaicRequests h) i]? = some e ∧
      mosaicState x r.address (firstAt x P m (mosaicRequests h) i + 1) = some e.after ∧ e.step = .face s runs ∧
      v ∉ z.disk.boundary ∧ v ∈ e.after.disk.boundary ∧
      ∀ σ g, P1649.On x r.address (firstAt x P m (mosaicRequests h) i + 1) σ g v → σ = s ∧
        (g : ℤ) = if s = .left then (sideLen x r.address (firstAt x P m (mosaicRequests h) i + 1) σ : ℤ) + 1 - st x P m (mosaicRequests h) i - δ
          else (sideLen x r.address (firstAt x P m (mosaicRequests h) i + 1) σ : ℤ) + 1 - sp x P m (mosaicRequests h) i + δ := by
  obtain ⟨z, e, s, runs, h1, -, h3, h4, h5, ⟨ρ, h6, h7⟩, -⟩ := P1648.face_read hi hr hv
  have hf : firstAt x P m (mosaicRequests h) i = requestStep x P (mosaicRequests h) m r.address (.beforeJump i) := by
    simp [requestStep, (jump_step hi (ring_jump hr).1 hv).1]
  have hz := h1.1
  have he := h1.2
  rw [← hf] at hz he
  have H := alive_of he
  obtain ⟨c, hc⟩ := H.1
  obtain ⟨z', hz', hpe, -, -, hw⟩ := step_data hc he
  cases hz.symm.trans hz'
  obtain ⟨o1, o2⟩ := P1514.ring_outer hr hv (by rw [← firstAt_eq hi]; exact he) h3
  have hwv := H.valid hw
  have hB := P656.boundary_nodup _ hwv.1
  -- the place on the boundary of the survivor
  have hm := hs
  rw [h7, List.mem_filter, List.mem_zipIdx_iff_getElem?] at hm
  obtain ⟨h8, h9⟩ := hm
  have h9 : v ∈ e.after.disk.boundary := by simpa using h9
  have e1 : (if s = .left then List.range' ⌊(runs.length : ℝ) * (cuts m r).1⌋₊ (⌊(runs.length : ℝ) * (cuts m r).2⌋₊ - ⌊(runs.length : ℝ) * (cuts m r).1⌋₊)
      else List.range' (runs.length - ⌊(runs.length : ℝ) * (cuts m r).2⌋₊) (⌊(runs.length : ℝ) * (cuts m r).2⌋₊ - ⌊(runs.length : ℝ) * (cuts m r).1⌋₊)) =
      List.range' (P1648.low0 s runs.length (st x P m (mosaicRequests h) i) (sp x P m (mosaicRequests h) i))
        (sp x P m (mosaicRequests h) i - st x P m (mosaicRequests h) i) := by
    rw [st_eq hi, sp_eq hi, o1, o2]
    unfold P1648.low0; split_ifs <;> rfl
  rw [e1] at h8
  have h4' : st x P m (mosaicRequests h) i < sp x P m (mosaicRequests h) i := by rw [st_eq hi, sp_eq hi, o1, o2]; exact h4
  have h5' : sp x P m (mosaicRequests h) i ≤ runs.length := by rw [sp_eq hi, o2]; exact h5
  generalize st x P m (mosaicRequests h) i = lo at *
  generalize sp x P m (mosaicRequests h) i = hi' at *
  set r0 := P1648.low0 s runs.length lo hi' + δ with hr0
  have hle : P1648.low0 s runs.length lo hi' + (hi' - lo) ≤ runs.length := by unfold P1648.low0; split_ifs <;> omega
  obtain ⟨h10, h11⟩ : δ < hi' - lo ∧ (if r0 = 0 then ρ else e.after.disk.boundary[r0 - 1]?.getD 0) = v := by
    dsimp only at h8
    rw [List.getElem?_map] at h8
    obtain ⟨w, hw, h8⟩ := Option.map_eq_some_iff.1 h8
    obtain ⟨g1, g2⟩ := List.getElem?_eq_some_iff.1 hw
    rw [List.length_range'] at g1
    rw [List.getElem_range', one_mul] at g2
    refine ⟨g1, ?_⟩
    rw [← hr0] at g2
    rw [g2]; exact h8
  have h12 : r0 ≠ 0 := by
    intro h0
    rw [ite_eq_left h0] at h11
    exact h6 (h11 ▸ h9)
  rw [ite_eq_right h12] at h11
  have hN : 2 ≤ runs.length := by omega
  obtain ⟨-, f1, f2, -⟩ := P1647.face_eats hc H.2 hz he h3 hN
  obtain ⟨-, -, g3, -, -, g6⟩ := P1648.outer_one hi hr hv hc H.2 h1 h3 hN hwv hpe
  obtain ⟨p1, p2, -⟩ := P1648.slot_place hwv g3
  have hvm := g6 v (List.mem_map.2 ⟨_, hs, rfl⟩)
  have hlen : r0 - 1 < e.after.disk.boundary.length := by
    cases s <;> simp only [SlotFrame.sideList] at f1 <;> omega
  have h13 : e.after.disk.boundary[r0 - 1]? = some v := by
    rw [List.getElem?_eq_getElem hlen] at h11 ⊢; exact congrArg some h11
  refine ⟨H, z, e, s, runs, hz, he, hw, h3, hvm.2, h9, fun σ g hO => ?_⟩
  obtain ⟨w, hw', hO⟩ := hO
  cases hw.symm.trans hw'
  have hg := (List.getElem?_eq_some_iff.1 hO).1
  rw [P1649.sideLen_eq hw]
  obtain ⟨p, p3, p4⟩ := p2 σ g v hO
  obtain rfl : p = r0 - 1 := by
    obtain ⟨a1, a2⟩ := List.getElem?_eq_some_iff.1 p3
    obtain ⟨b1, b2⟩ := List.getElem?_eq_some_iff.1 h13
    exact (hB.getElem_inj_iff).1 (a2.trans b2.symm)
  clear_value r0
  cases s <;> cases σ <;> simp only [P1648.low0, P1648.act0, P1648.sg, SlotFrame.sideList, reduceCtorEq, ite_true, ite_false, true_and, false_and] at * <;> omega

end CriticalFK.P1804
