import CriticalFK.P2121Prev
import CriticalFK.P1883Cover
import CriticalFK.P1883Zero
import CriticalFK.P1647Jump
import CriticalFK.P1629Normal

/-! P2121: a child born at a ring. The first slot of its disk is on the inner side of one slice of the ring and is consumed by a piece of
the child; the ports of the code show this pair, so the same slice stands at the birth of the child in every chart of the code. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2121
open I01 P872 P873
open P965 (innerBefore arc)
open P865 (firstAt firstAt_eq request_eq adm_of isRing Adm rings mem_rings)

variable {c : FiniteChartCode} {x x' : PalmSample} {P P' : ℝ} {m m' : MosaicMarks}

/-- Every slot of the disk inside of a designated ring is on the inner side of a slice of this ring. -/
theorem inner_slice {i : ℕ} {n : S12.Address} (hx : c.Realized x P m) (h0 : i ∈ rings (P865.reqs c) n) {z e s runs}
    (hz : mosaicState x n (firstAt x P m (P865.reqs c) i) = some z)
    (he : (mosaicTrace x n)[firstAt x P m (P865.reqs c) i]? = some e) (hs : e.step = .face s runs) {v : ℕ}
    (hv : v ∈ e.child.boundary) : ∃ j r b, (P865.reqs c)[j]? = some r ∧ isRing r = true ∧ r.address = n ∧
      firstAt x P m (P865.reqs c) j = firstAt x P m (P865.reqs c) i ∧ (v, b) ∈ chartInterface x P c.key.requests m (j, true, 1) := by
  have A : Adm x P (P865.reqs c) m := adm_of hx.1
  obtain ⟨d, hd⟩ := P1118.caller_of_state hz
  obtain ⟨z', hz', hpe, hex, -, hw⟩ := step_data hd he
  cases hz.symm.trans hz'
  have hF := P1172.event_face hpe hs
  have hR : e.child.boundary.length = runs.sum := by rw [P656.boundary_length]; exact hF.2.1.symm
  have hN := (P1646.Gap5_of.2 x n _ z e s runs hz he hs).2.1
  obtain ⟨p, hp⟩ := List.mem_iff_getElem?.1 hv
  have h1 := (List.getElem?_eq_some_iff.1 hp).1
  rw [hR] at h1
  obtain ⟨o, h2, h3⟩ := P1883.back_place h1
  have mono := fun {o o'} => P1648.inner_mono (facePanel x.2.1 z e) (o := o) (o' := o')
  obtain ⟨q, h4, h5, h6⟩ := P1883.step_at (f := innerBefore (facePanel x.2.1 z e)) (P1683.before_zero _) (N := runs.length)
    (o := if s = .left then o else runs.sum - 1 - o) (by rw [hN]; split_ifs <;> omega)
  obtain ⟨j, r, hj, h1, rfl, k3, k4, k5⟩ := P865.ring_full A h0 he hs h4
  have hv := A.valid j r hj
  obtain ⟨z1, e1, s1, runs1, g1, -, g2, g3, g4, g5, g6, -⟩ := P1648.face_read hj h1 hv
  have hf : requestStep x P (mosaicRequests c.key.requests) m r.address (.beforeJump j) = firstAt x P m (P865.reqs c) i := by
    rw [← k3]; simp [requestStep, (P865.jump_step hj (P865.ring_jump h1).1 hv).1]
  have k1 := g1.1
  have k2 := g1.2
  rw [hf] at k1 k2
  cases hz.symm.trans k1
  cases he.symm.trans k2
  cases hs.symm.trans g2
  obtain ⟨o1, o2⟩ := P1514.ring_outer h1 hv (by rw [← firstAt_eq hj, k3]; exact he) hs
  rw [o1] at k4
  rw [o2] at k5
  have m1 := mono k4
  have m2 : innerBefore (facePanel x.2.1 z e) (q + 1) ≤ _ := mono (Nat.succ_le_of_lt k5)
  generalize ⌊(runs.length : ℝ) * (P1514.cuts m r).1⌋₊ = lo at *
  generalize ⌊(runs.length : ℝ) * (P1514.cuts m r).2⌋₊ = hi at *
  obtain ⟨b, h10⟩ := P1883.arc_in (f := fun r => (runs.sum - r) % runs.sum) (v := v) (B := e.child.boundary) (o := o)
    (lo := if s = .left then innerBefore (facePanel x.2.1 z e) lo else runs.sum - innerBefore (facePanel x.2.1 z e) hi)
    (hi := if s = .left then innerBefore (facePanel x.2.1 z e) hi else runs.sum - innerBefore (facePanel x.2.1 z e) lo)
    (by split_ifs at h5 h6 ⊢ <;> omega) (by split_ifs at h5 h6 ⊢ <;> omega) (by simp only [h3]; exact hp)
  exact ⟨j, r, b, hj, h1, rfl, k3, g6 ▸ h10⟩

/-- A label at the head of an interface is on it. -/
theorem of_head {q : BoundaryPort} {v : ℕ} (h : (P1800.labels x P c.key.requests m q).head? = some v) :
    ∃ b, (v, b) ∈ chartInterface x P c.key.requests m q := by
  obtain ⟨⟨a, b⟩, h1, h2⟩ := List.mem_map.1 (List.mem_of_mem_head? h)
  cases h2; exact ⟨b, h1⟩

/-- **The first slot of a caller is consumed by one of its own pieces.** -/
theorem root_input (H : Fine c P m x) {i : ℕ} {a : S12.Address} {t : MosaicTime}
    (hi : (P1752.reqs c)[i]? = some (.terminal a t)) : ∃ d j r y b, mosaicCaller x a = some d ∧
      (P1752.reqs c)[j]? = some r ∧ r.address = a ∧ ¬ IsCentral r ∧ (y = 0 ∨ y = 1) ∧
      (birth x d).frame.active ∈ d.disk.boundary ∧
      ((birth x d).frame.active, b) ∈ chartInterface x P c.key.requests m (j, false, y) := by
  have A : Adm x P (P865.reqs c) m := adm_of H.real.1
  obtain ⟨d, hd, -⟩ := A.darts hi
  have hs0 := P873.state_zero hd
  have hpos : 0 < (birth x d).disk.filling.1 := by
    obtain ⟨w, hw, hp⟩ := A.alive i a t hi
    have hw : mosaicState x a (readMosaicPiece x P (P865.reqs c) m i (.terminal a t)).first = some w := hw
    rcases Nat.eq_zero_or_pos (mosaicTrace x a).length with h | h
    · have h1 := P1374.state_length (by rw [hw]; rfl)
      rw [Nat.le_zero.1 (h1.trans h.le), hs0] at hw
      exact Option.some.inj hw ▸ hp
    · obtain ⟨z', hz', hv, -⟩ := step_data hd (List.getElem?_eq_getElem h)
      cases hs0.symm.trans hz'
      exact P874.valid_pos hv.1
  have hmem : (birth x d).frame.active ∈ d.disk.boundary := P1312.frame_boundary hd hs0 hpos (.inl rfl)
  rcases Nat.eq_zero_or_pos (P1752.pieceOf c x P m i (.terminal a t)).first with h0 | h0
  · have hb : ∃ b, ((birth x d).frame.active, b) ∈ chartInterface x P c.key.requests m (i, false, 0) := by
      have ha : (P1752.pieceOf c x P m i (.terminal a t)).after = some (birth x d) := by
        rw [← hs0, ← h0]; rfl
      rw [P1647.interface_eq x P hi]
      simp only [Bool.false_eq_true, ite_false]
      unfold MosaicPiece.inputs
      rw [request_eq]
      simp only [ha]
      split_ifs
      · obtain ⟨n, hn⟩ := List.mem_iff_getElem?.1 hmem
        exact ⟨n, List.mk_mem_zipIdx_iff_getElem?.2 hn⟩
      · exact ⟨0, by simp [List.zipIdx_cons]⟩
    obtain ⟨b, hb⟩ := hb
    exact ⟨d, i, _, 0, b, hd, hi, rfl, (by rintro ⟨_, _, h⟩; cases h), .inl rfl, hmem, hb⟩
  · obtain ⟨j, r, hj, ha, hk, h1, h2⟩ := covered H H.real _ i _ hi (.inr (.inr ⟨a, t, rfl⟩)) rfl h0
    have ha : r.address = a := ha
    subst ha
    have h1 : (P1752.pieceOf c x P m j r).first = 0 := Nat.le_zero.1 h1
    rcases hk with hk | hk
    · cases r with
      | sweep a u v =>
        have hv := A.valid j _ hj
        obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 hv.2.2.1
        have hw' : mosaicState x a (P1752.pieceOf c x P m j (.sweep a u v)).last = some w := hw
        have hz : (P1752.pieceOf c x P m j (.sweep a u v)).before = some (birth x d) := by
          rw [← hs0, ← h1]; rfl
        have hE := P1649.active_gone hd h2 hs0 hw'
        have hh := P1883.fresh_head hE
        have hin : (P1752.pieceOf c x P m j (.sweep a u v)).inputs = (birth x d).freshSides w.disk.boundary := by
          unfold MosaicPiece.inputs; rw [request_eq]; simp only [hz, hw]
        have : ∃ b, ((birth x d).frame.active, b) ∈ chartInterface x P c.key.requests m (j, false, 0) := by
          refine of_head ?_
          unfold P1800.labels
          rw [P1647.interface_eq x P hj]
          simp only [Bool.false_eq_true, ite_false]
          exact (congrArg (fun L => (((L[0]?).getD []).map Prod.fst).head?) hin).trans hh
        obtain ⟨b, hb⟩ := this
        exact ⟨d, j, _, 0, b, hd, hj, rfl, (by rintro ⟨_, _, h⟩; cases h), .inl rfl, hmem, hb⟩
      | _ => cases hk
    · obtain ⟨k, s, hk1, hk2, hk3, hk4, hk5⟩ : ∃ k s, (P865.reqs c)[k]? = some s ∧ s.address = r.address ∧ s.isJump = true ∧
          firstAt x P m (P865.reqs c) k = 0 ∧ (readMosaicPiece x P (P865.reqs c) m k s).holdsRoot := by
        by_cases hr : isRing r = true
        · obtain ⟨k, -, s, q1, q2, q3, q4, q5⟩ := P1883.root_slice H.real (mem_rings.2 ⟨r, hj, hr, rfl⟩)
          exact ⟨k, s, q1, q2, q3, q4.trans ((firstAt_eq hj).trans h1), q5⟩
        · refine ⟨j, r, hj, rfl, hk, (firstAt_eq hj).trans h1, ?_⟩
          cases r <;> first | (cases hk; done) | (exact absurd rfl hr) | skip
          unfold MosaicPiece.holdsRoot; rw [request_eq]; trivial
      obtain ⟨z, hz, hz1, -⟩ := P1883.jump_head H.real hk1 hk3
      rw [hk4, hk2] at hz
      obtain rfl := Option.some.inj (hz.symm.trans hs0)
      obtain ⟨b, hb⟩ := of_head (hz1 hk5)
      exact ⟨d, k, s, 0, b, hd, hk1, hk2, (by rintro ⟨_, _, rfl⟩; cases hk3), .inl rfl, hmem, hb⟩

/-- The darts of a child belong to the step of its birth. -/
theorem child_place {n : S12.Address} {s : ℕ} {d} (hd : mosaicCaller x (child n s) = some d) :
    ∃ l, P1302.childStep x (child n s) = some l ∧ nameDarts x (child n s) ⊆ At x n l := by
  obtain ⟨l, e, h1, h2, h3⟩ := P1597.childStep_child hd
  obtain ⟨cn, hc⟩ : ∃ cn, mosaicCaller x n = some cn := by
    rw [mosaicCaller_child] at hd
    obtain ⟨cn, hc, -⟩ := Option.bind_eq_some_iff.1 hd
    exact ⟨cn, hc⟩
  refine ⟨l, h1, ?_⟩
  rw [P865.nameDarts_eq hd, h3]
  exact child_at hc h2

/-- **A child born at a ring.** If one good chart has a designated face jump at the birth, then one request stands at the birth in all
charts. -/
theorem ring_child (H : Fine c P m x) {n : S12.Address} {s i j : ℕ} {t : MosaicTime} {r : MosaicRequest}
    (hi : (P1752.reqs c)[i]? = some (.terminal (child n s) t)) (hj : (P1752.reqs c)[j]? = some r) (hr : isRing r = true)
    (ha : r.address = n) (hb : P1302.childStep x (child n s) = some (P1752.pieceOf c x P m j r).first) :
    ∃ k q, (P1752.reqs c)[k]? = some q ∧ q.isJump = true ∧ q.address = n ∧
      ∀ x' P' m', c.Realized x' P' m' → P1302.childStep x' (child n s) = some (P1752.pieceOf c x' P' m' k q).first := by
  subst ha
  have A : Adm x P (P865.reqs c) m := adm_of H.real.1
  obtain ⟨d, i2, r2, y, b, hd, hi2, ha2, hc2, hy, hmem, hin⟩ := root_input H hi
  obtain ⟨l, e, h1, h2, h3⟩ := P1597.childStep_child hd
  obtain rfl : l = (P1752.pieceOf c x P m j r).first := Option.some.inj (h1.symm.trans hb)
  obtain ⟨-, e', z, side, runs, -, g1, g2, -, -, g3, -⟩ := P865.ring_read hr (A.valid j r hj)
  obtain rfl := Option.some.inj (h2.symm.trans g1)
  rw [h3] at hmem
  obtain ⟨k, q, b', hk, hq, hqa, -, hout⟩ := inner_slice H.real (mem_rings.2 ⟨r, hj, hr, rfl⟩) (by rw [firstAt_eq hj]; exact g2)
    (by rw [firstAt_eq hj]; exact h2) g3 hmem
  refine ⟨k, q, hk, (P865.ring_jump hq).1, hqa, fun x' P' m' hx' => ?_⟩
  have A' : Adm x' P' (P865.reqs c) m' := adm_of hx'.1
  obtain ⟨d', hd', -⟩ := A'.darts hi
  obtain ⟨l', h4, h5⟩ := child_place hd'
  obtain ⟨u, v, w, p1, p2⟩ := P1629.common_all H.real (List.getElem?_eq_some_iff.1 hk).1 (List.getElem?_eq_some_iff.1 hi2).1
    (.inr rfl) hy ⟨_, _, _, hout, hin⟩ hx'
  have := P865.touch_step A' hk hq hqa (s := s) ⟨i2, r2, y, hi2, hc2, ha2 ▸ .refl, u, v, w, p1, p2⟩ h5
  rw [h4, ← this, firstAt_eq hk]

end CriticalFK.P2121
