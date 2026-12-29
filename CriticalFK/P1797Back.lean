import CriticalFK.P1797Cons

/-! P1797: what a slice of a ring reads; sweeps and rings as sources. The proofs are those of P1684; the weights need not be even
(`P1629.Full.zero` for `P1630.even`), and the discrepancy part of a formula is read too (`P1629.Full.reads`). -/
noncomputable section
open Set
open scoped Classical BigOperators
namespace CriticalFK.P1797

section backFile
open I01 S03 P872 P873 P875 P1514 P965 P1684 P1629.Full
open P1683 hiding Good even_glued even_piece good_birth good_bridge good_inner good_key good_outer good_slices good_sweep good_terminal good_two good_zero jump_change move_change ring_outer sweep_change terminal_row walk
open P865 hiding reqs
variable {c : FiniteChartCode} {x : PalmSample} {P : ℝ} {m : MosaicMarks} {u n a v N : ℕ}
/-- **Inner side:** a list read backwards from its root. -/
theorem back_place {D : List ℕ} {g : ℕ → ℕ} (hg : ∀ r, g r = D[(D.length - r) % D.length]?.getD 0) (hun : u + n ≤ D.length)
    (ha : ((List.range' u n).map g)[a]? = some v) (h0 : ∀ w ∈ P1629.Full.zero c x P m, w (g 0) = 0) (F : Fair c x P m N (full D))
    (F1 : Fair c x P m N (pre g u)) : ∃ r, D[r]? = some v ∧ Near c x P m (N + 2) (crn D r) (ori 1 ((List.range' u n).map g) a v) := by
  obtain ⟨hl, hv, ht⟩ := range_get ha
  have hp : 0 < D.length := by omega
  rcases Nat.eq_zero_or_pos (u + a) with h | h
  · obtain ⟨rfl, rfl⟩ : u = 0 ∧ a = 0 := by omega
    refine ⟨0, ?_, near_of (by simp [ori]) fun w hw => ?_⟩
    · rw [hv, hg]; simp [hp]
    · have := h0 w hw
      simp only [Nat.add_zero] at hv
      simp [ori, crn, hv, this, total_nil]
  · have hlt : D.length - (u + a) < D.length := by omega
    refine ⟨D.length - (u + a), ?_, ?_⟩
    · rw [hv, hg, Nat.mod_eq_of_lt hlt, List.getElem?_eq_getElem hlt]; rfl
    refine (F.sub F1).congr ?_ fun w hw => ?_
    · change ((D.length - (u + a) : ℕ) : ℤ) - -(a : ℤ) = D.length - u; omega
    change total (D.take (D.length - (u + a))) w - -(total (((List.range' u n).map g).take a) w + w v) = total D w - (pre g u).2 w
    have e1 := pre_split (f := g) (u := u) (n := a) w
    have e2 : (pre g (u + a + 1)).2 w = (pre g (u + a)).2 w + w (g (u + a)) := Finset.sum_range_succ _ _
    have e3 : (pre g (u + a + 1)).2 w = total (D.reverse.take (u + a)) w + w (g 0) := by
      change ∑ r ∈ Finset.range (u + a + 1), w (g r) = _
      rw [Finset.sum_range_succ', total_take _ w _ (by simp; omega)]
      congr 1
      refine Finset.sum_congr rfl fun r hr => ?_
      have hr := Finset.mem_range.1 hr
      rw [hg, Nat.mod_eq_of_lt (by omega), List.getElem?_reverse (by omega)]
      congr 3; omega
    rw [take_reverse_total (by omega), h0 w hw] at e3
    rw [ht, hv]
    linarith

/-- **Outer side:** the new slots of the survivor; `ρ` is the root of the ring. -/
theorem front_place {B : List ℕ} {f : ℕ → ℕ} {ρ : ℕ} (hf : ∀ r, f r = if r = 0 then ρ else B[r - 1]?.getD 0) (hρ : ρ ∉ B) (hun : u + n ≤ B.length + 1)
    (ha : ((List.range' u n).map f)[a]? = some v) (hvB : v ∈ B) (h0 : ∀ w ∈ P1629.Full.zero c x P m, w ρ = 0)
    (F1 : Fair c x P m N (pre f u)) : ∃ r, r + 1 = u + a ∧ B[r]? = some v ∧ Near c x P m (N + 2) (crn B r) (ori 0 ((List.range' u n).map f) a v) := by
  obtain ⟨hl, hv, ht⟩ := range_get ha
  have h : u + a ≠ 0 := by
    intro h
    rw [h, hf, if_pos rfl] at hv
    exact hρ (hv ▸ hvB)
  obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero h
  have hlt : r < B.length := by omega
  refine ⟨r, hr.symm, ?_, ?_⟩
  · rw [hv, hf, if_neg h, hr, Nat.succ_sub_one, List.getElem?_eq_getElem hlt]; rfl
  refine (F1.sub fair_one).congr ?_ fun w hw => ?_
  · change (r : ℤ) - a = u - 1; omega
  change total (B.take r) w - total (((List.range' u n).map f).take a) w = (pre f u).2 w - 0
  have e1 := pre_split (f := f) (u := u) (n := a) w
  have e3 : (pre f (r + 1)).2 w = total (B.take r) w + w ρ := by
    change ∑ r ∈ Finset.range (r + 1), w (f r) = _
    rw [Finset.sum_range_succ', total_take _ w _ hlt.le]
    congr 1
    · exact Finset.sum_congr rfl fun r hr => by rw [hf, if_neg (Nat.succ_ne_zero r), Nat.add_sub_cancel]
    · rw [hf, if_pos rfl]
  rw [h0 w hw] at e3
  rw [hr, e3] at e1
  rw [ht]
  linarith

end backFile

section makeFile
open I01 S03 P872 P873 P875 P1514 P965 P1684 P1629.Full
open P1683 hiding Good even_glued even_piece good_birth good_bridge good_inner good_key good_outer good_slices good_sweep good_terminal good_two good_zero jump_change move_change ring_outer sweep_change terminal_row walk
open P865 hiding reqs
open P1345 (Tiled loAt hiAt loAt_eq hiAt_eq outerAt_cut)
variable {c : FiniteChartCode} {x : PalmSample} {P : ℝ} {m : MosaicMarks} {n : S12.Address} {T : ℕ}
/-- **A measured state has a fair rim.** -/
theorem state_fair (N : Nice c x P m) (H : Here c x P m n T) (hb : Busy c n) {w} (hw : mosaicState x n T = some w) :
    Fair c x P m (dep c + 2) (full w.disk.boundary) := by
  obtain ⟨d, hd, h0⟩ := trace_pos N (here_named H)
  obtain ⟨z, hz, vz, az⟩ := here_state N (here_zero N H)
  obtain ⟨w', hw', vw, aw⟩ := here_state N H
  obtain rfl := Option.some.inj (hw.symm.trans hw')
  have e0 : z.disk = d.disk := by
    obtain rfl := Option.some.inj (hz.symm.trans (P874.requestState_zero hd)); rfl
  have R := rim_fair N hb hd
  rw [← e0] at R
  have G : Fair c x P m (dep c + 1) ((sd x n .left T - sd x n .left 0) + (sd x n .right T - sd x n .right 0)) := Fair.add (side_walk N H .left) (side_walk N H .right)
  have hq : (reqs c).length + 2 ≤ dep c + 1 := by unfold dep; omega
  refine ((R.mono hq).add G).congr ?_ fun ω hω => ?_
  · rw [sd_eq hw, sd_eq hw, sd_eq hz, sd_eq hz]
    change _ = (full z.disk.boundary).1 + (((full w.frame.left).1 - (full z.frame.left).1) + ((full w.frame.right).1 - (full z.frame.right).1))
    rw [(full_state vz).1, (full_state vw).1]; ring
  · rw [sd_eq hw, sd_eq hw, sd_eq hz, sd_eq hz]
    change _ = (full z.disk.boundary).2 ω + (((full w.frame.left).2 ω - (full z.frame.left).2 ω) + ((full w.frame.right).2 ω - (full z.frame.right).2 ω))
    rw [(full_state vz).2 ω (az ω hω).1 (az ω hω).2, (full_state vw).2 ω (aw ω hω).1 (aw ω hω).2]; ring

/-- What a slice of a designated ring reads. -/
structure Read (c : FiniteChartCode) (x : PalmSample) (P : ℝ) (m : MosaicMarks) (i : ℕ) (r : MosaicRequest)
    (z : PeelState (ST1.representative x.2.1.1.1)) (e : PeelEvent (ST1.representative x.2.1.1.1)) (s : F14.Side) (runs : List ℕ) (ρ lo hi : ℕ) : Prop where
  state : mosaicState x r.address (firstAt x P m (reqs c) i) = some z
  event : (mosaicTrace x r.address)[firstAt x P m (reqs c) i]? = some e
  step : e.step = .face s runs
  peel : IsPeelEvent x.2.1 z e
  exact : Exact z.disk
  succ : mosaicState x r.address (firstAt x P m (reqs c) i + 1) = some e.after
  pos : 0 < runs.length
  face : EmbeddedFace x.2.1 z s runs e.child e.after.disk
  off : ρ ∉ e.after.disk.boundary
  zero : ∀ w ∈ P1629.Full.zero c x P m, w ρ = 0
  ring : P1646.Ring (facePanel x.2.1 z e) (!decide (s = .left)) runs.length runs.sum
      (fun r => if r = 0 then ρ else e.after.disk.boundary[r - 1]?.getD 0) (fun r => e.child.boundary[(runs.sum - r) % runs.sum]?.getD 0)
  lt : lo < hi
  le : hi ≤ runs.length
  labels : ∀ b, sliceLabels (readMosaicPiece x P (reqs c) m i r) b = ((facePanel x.2.1 z e).interface lo hi b).map Prod.fst
  outLo : Fair c x P m (cutd c) (outs (facePanel x.2.1 z e) lo)
  outHi : Fair c x P m (cutd c) (outs (facePanel x.2.1 z e) hi)
  inLo : Fair c x P m (cutd c) (inns (facePanel x.2.1 z e) lo)
  inHi : Fair c x P m (cutd c) (inns (facePanel x.2.1 z e) hi)
  outAll : Fair c x P m (cutd c) (outs (facePanel x.2.1 z e) runs.length)

theorem face_cuts (N : Nice c x P m) {i r} (hi : (reqs c)[i]? = some r) (hr : isRing r = true) :
    ∃ z e s runs ρ lo hi, Read c x P m i r z e s runs ρ lo hi := by
  have hi0 : i ∈ rings (reqs c) r.address := mem_rings.2 ⟨r, hi, hr, rfl⟩
  obtain ⟨d, z, e, s, runs, hd, hz, he, hs, HT, -, hin⟩ := P1345.ring_tiled N.adm hi hr
  obtain ⟨z', hz', hpe, hx, -, hz1⟩ := step_data hd he
  obtain rfl := Option.some.inj (hz.symm.trans hz')
  have hF := P1172.event_face hpe hs
  have hpos := hF.1
  obtain ⟨ρ, hρ, H⟩ := P1646.face_ring hpe.1.1 hs hF (P874.valid_pos hpe.1)
  have hm0 : i ∈ P1345.mates x P m (reqs c) r.address i := Finset.mem_filter.2 ⟨hi0, rfl⟩
  have hsl : ∀ j ∈ P1345.mates x P m (reqs c) r.address i, ∀ b w, slots x P m (reqs c) j b w = ∑ o ∈ span x P m (reqs c) j, cell (facePanel x.2.1 z e) b w o := by
    intro j hj b w
    obtain ⟨hj, hf⟩ := Finset.mem_filter.1 hj
    obtain ⟨r', hr', h1, ha⟩ := mem_rings.1 hj
    have hz2 : mosaicState x r'.address (firstAt x P m (reqs c) j) = some z := by rw [ha, hf]; exact hz
    have he2 : (mosaicTrace x r'.address)[firstAt x P m (reqs c) j]? = some e := by rw [ha, hf]; exact he
    exact slots_span hr' (slots_ring hr' h1 (N.adm.valid j r' hr') hz2 he2 b).2.2
  have hch : ∀ j ∈ P1345.mates x P m (reqs c) r.address i, ∃ q, (reqs c)[j]? = some q ∧ q.isChunk = true := fun j hj => slice_chunk (Finset.mem_filter.1 hj).1
  obtain ⟨⟨G1, G2⟩, G3, G4⟩ := cut_fair HT hch hsl hin hm0
  obtain ⟨g1, g2, -⟩ := slots_ring hi hr (N.adm.valid i r hi) hz he true
  refine ⟨z, e, s, runs, ρ, _, _, ⟨hz, he, hs, hpe, hx, hz1, hpos, hF, hρ, fun w hw => ?_, H, HT.pos i hm0, HT.top i hm0, fun b => ?_, G1, G2, G3, G4, ?_⟩⟩
  · obtain ⟨R, S, hR, -, -, -, hb, hl, -⟩ := H.ex
    obtain ⟨j, hj, hj0⟩ := hR.surj 0 hpos
    have hlab := hl j hj
    rw [hj0] at hlab
    obtain ⟨i', r', hi', h1, h2, h3, h4, h5⟩ := ring_full N.adm hi0 he hs (hb j hpos)
    obtain ⟨g1, g2, g3⟩ := slots_ring (z := z) (e := e) hi' h1 (N.adm.valid i' r' hi') (by rw [h2, h3]; exact hz) (by rw [h2, h3]; exact he) true
    have hmem : ρ ∈ sliceLabels (readMosaicPiece x P (reqs c) m i' r') true := by
      rw [g3]
      unfold RingPanel.interface
      rw [List.zipIdx_map_fst]
      exact List.mem_filterMap.2 ⟨j, List.mem_filter.2 ⟨List.mem_finRange _, decide_eq_true ⟨h4, h5, hj⟩⟩, by simpa using hlab⟩
    refine even_glued hw hi' (ring_jump h1).1 g1 (g2 ▸ List.mem_singleton_self _) (List.mem_append_right _ hmem) hρ ?_
    rw [g3] at hmem
    exact outer_off hpe.1.1 hmem
  · rw [loAt_eq hi, hiAt_eq hi]; exact (slots_ring hi hr (N.adm.valid i r hi) hz he b).2.2
  · obtain ⟨g, -⟩ := good_slices (x := x) (P := P) (m := m) hch
    refine (fair_good (g.mono (Nat.le_succ _))).congr (ring_lengths N.adm hi0 he hs).1.symm fun w _ => ?_
    exact (ring_slots N.adm hi0 hz he hs true w).symm

end makeFile

section pairFile
open I01 S03 P872 P873 P875 P1514 P965 P1684 P1629.Full
open P1683 hiding Good even_glued even_piece good_birth good_bridge good_inner good_key good_outer good_slices good_sweep good_terminal good_two good_zero jump_change move_change ring_outer sweep_change terminal_row walk
open P865 hiding reqs
variable {c : FiniteChartCode} {x : PalmSample} {P : ℝ} {m : MosaicMarks} {b : S12.Address} {i T v a : ℕ} {X : Crd}
theorem sweep_pair (N : Nice c x P m) {n t u} (hi : (reqs c)[i]? = some (.sweep n t u)) {z w} (hz : mosaicState x n (firstAt x P m (reqs c) i) = some z)
    (hw : mosaicState x n (lastAt x P m (reqs c) i) = some w) {k : ℕ} (hv : (sideOf k w.frame)[a]? = some v) (hn : v ∉ z.disk.boundary) (hC : Cons c x P m v X b T) :
    Near c x P m (deep c b) X (ori k (sideOf k w.frame) a v) := by
  have hM : Moves (reqs c) n i (.sweep n t u) := ⟨hi, rfl, .inl rfl⟩
  have H := (moves_here (x := x) (P := P) (m := m) hM).2
  have hlt := moves_lt N.adm hM
  obtain ⟨w', hw', vw, aw⟩ := here_state N H
  obtain rfl := Option.some.inj (hw.symm.trans hw')
  obtain ⟨U, hU, G⟩ := read_side (fun ω hω => (aw ω hω).1) hv
  have G2 : Near c x P m (far c b) X U := by
    refine meet_state N H hw hU hC ?_
    rcases where_new N (here_named H) hlt.le hz hw (side_mem vw hv) hn hC with ⟨rfl, h⟩ | h
    · exact .inl ⟨rfl, here_end N hC.1 hM h, by omega⟩
    · exact .inr h
  exact ((G2.mono (Nat.le_succ _)).trans (G.symm.mono (by omega))).mono (by unfold deep; omega)

theorem outer_pair (N : Nice c x P m) {r} (hi : (reqs c)[i]? = some r) (hr : isRing r = true) {z e s runs ρ lo hi'} (R : Read c x P m i r z e s runs ρ lo hi')
    (hv : (sliceLabels (readMosaicPiece x P (reqs c) m i r) true)[a]? = some v) (hB : v ∈ e.after.disk.boundary) (hC : Cons c x P m v X b T) :
    Near c x P m (deep c b) X (ori 0 (sliceLabels (readMosaicPiece x P (reqs c) m i r) true) a v) := by
  have hj := (ring_jump hr).1
  have hM : Moves (reqs c) r.address i r := ⟨hi, rfl, .inr hj⟩
  have H := (moves_here (x := x) (P := P) (m := m) hM).2
  have hl := jump_last N hi hj
  rw [hl] at H
  obtain ⟨w', hw', vw, aw⟩ := here_state N H
  obtain rfl := Option.some.inj (R.succ.symm.trans hw')
  have hb : Busy c r.address := ⟨i, r, hi, (moves_kind hM).1, (moves_kind hM).2, .refl⟩
  have FB := state_fair N H hb R.succ
  have hNB : runs.length ≤ e.after.disk.boundary.length + 1 := by
    obtain ⟨-, -, hq, -⟩ := R.face
    have := P874.valid_pos R.peel.1
    rw [P656.boundary_length]; omega
  set f : ℕ → ℕ := fun r => if r = 0 then ρ else e.after.disk.boundary[r - 1]?.getD 0 with hf
  have hle := R.lt.le
  have hlo := R.le
  have e1 : sliceLabels (readMosaicPiece x P (reqs c) m i r) true =
      (List.range' (if (!decide (s = .left)) = true then runs.length - hi' else lo) (hi' - lo)).map f := by
    rw [R.labels, R.ring.outer hle hlo]; split_ifs <;> rfl
  have Fall : Fair c x P m (cutd c) (pre f runs.length) := R.outAll.congr rfl fun ω _ => by
    rw [outs_pre R.ring le_rfl]; split_ifs
    · simp [pre]; rfl
    · rfl
  have F1 := outs_front R.ring hle hlo R.outLo R.outHi Fall
  rw [e1] at hv ⊢
  obtain ⟨p, hp, hpv, G⟩ := front_place (B := e.after.disk.boundary) (f := f) (fun _ => rfl) R.off (by split_ifs <;> omega) hv hB R.zero F1
  -- the slot is new
  have hal := (range_get hv).1
  have hpN : p + 1 < runs.length := by rw [hp]; split_ifs <;> omega
  have hnew := (P1646.new_slots R.exact R.peel.1.1 vw.1 R.face (P874.valid_pos R.peel.1) hpv).2 hpN
  -- the active slot
  have hact := P1646.active_place R.exact R.peel R.step (by omega)
  have hA : ∃ p0, e.after.disk.boundary[p0]? = some e.after.frame.active ∧ Fair c x P m (cutd c + 1) (crn e.after.disk.boundary p0) := by
    have hlt : (if s = .left then 0 else runs.length - 2) < e.after.disk.boundary.length := by split_ifs <;> omega
    have hav : e.after.disk.boundary[if s = .left then 0 else runs.length - 2]? = some e.after.frame.active := by
      rw [hact, List.getElem?_eq_getElem hlt]; rfl
    refine ⟨_, hav, ?_⟩
    split_ifs with hs
    · rw [crn_zero]; exact fair_zero
    · rw [if_neg hs] at hav
      refine (Fall.add (fair_two)).congr ?_ fun ω hω => ?_
      · change ((runs.length - 2 : ℕ) : ℤ) = runs.length + -2; omega
      · change total (e.after.disk.boundary.take (runs.length - 2)) ω = (pre f runs.length).2 ω + 0
        have h2 := take_succ_total hav ω
        rw [(aw ω hω).1] at h2
        obtain ⟨M, hM'⟩ : ∃ M, runs.length = M + 2 := ⟨runs.length - 2, by omega⟩
        rw [hM'] at h2 ⊢
        simp only [Nat.add_sub_cancel] at h2 ⊢
        have h3 : (pre f (M + 2)).2 ω = total (e.after.disk.boundary.take (M + 1)) ω + ω ρ := by
          change ∑ r ∈ Finset.range (M + 1 + 1), ω (f r) = _
          rw [Finset.sum_range_succ', total_take _ ω _ (by omega)]
          rfl
        rw [h3, R.zero ω hω, h2]; ring
  obtain ⟨p0, hp0, F0⟩ := hA
  obtain ⟨U, hU⟩ := slot_exists vw hB
  have G1 := near_turn (N := dep c + 3) vw hpv hp0 hU (FB.mono (by omega)) (F0.mono (by unfold cutd dep; omega))
  have G2 : Near c x P m (far c b) X U := by
    refine meet_state N H R.succ hU hC ?_
    rcases where_new N (here_named H) (Nat.le_succ _) R.state R.succ hB hnew hC with ⟨rfl, h⟩ | h
    · exact .inl ⟨rfl, h, by omega⟩
    · exact .inr h
  have G3 := (G2.mono (show far c b ≤ far c b + dep c + (reqs c).length + 6 by omega)).trans (G1.symm.mono (by omega))
  exact (G3.trans (G.mono (by unfold cutd; omega))).mono (by unfold deep; omega)

theorem inner_pair (N : Nice c x P m) {r} (hi : (reqs c)[i]? = some r) (hr : isRing r = true) {z e s runs ρ lo hi'} (R : Read c x P m i r z e s runs ρ lo hi')
    (hv : (sliceLabels (readMosaicPiece x P (reqs c) m i r) false)[a]? = some v) (hC : Cons c x P m v X b T) :
    Near c x P m (deep c b) X (ori 1 (sliceLabels (readMosaicPiece x P (reqs c) m i r) false) a v) := by
  have hj := (ring_jump hr).1
  have hM : Moves (reqs c) r.address i r := ⟨hi, rfl, .inr hj⟩
  have H := (moves_here (x := x) (P := P) (m := m) hM).1
  have hle := R.lt.le
  have hlo := R.le
  have hsum : e.child.boundary.length = runs.sum := (P656.boundary_length _).trans R.face.2.1.symm
  set g : ℕ → ℕ := fun r => e.child.boundary[(runs.sum - r) % runs.sum]?.getD 0 with hg
  have e1 : sliceLabels (readMosaicPiece x P (reqs c) m i r) false =
      (List.range' (if (!decide (s = .left)) = true then runs.sum - innerBefore (facePanel x.2.1 z e) hi' else innerBefore (facePanel x.2.1 z e) lo)
        (innerBefore (facePanel x.2.1 z e) hi' - innerBefore (facePanel x.2.1 z e) lo)).map g := by
    have h1 := (inns_pre R.ring R.pos hlo 0).1
    have h2 := (inns_pre R.ring R.pos (hle.trans hlo) 0).1
    rw [R.labels, R.ring.inner]
    split_ifs
    · congr 2; omega
    · rfl
  have hl := (range_get (e1 ▸ hv)).1
  have hsl := (range_get (e1 ▸ hv)).2.1
  have hbd := (inns_pre R.ring R.pos hlo 0).1
  have hun : (if (!decide (s = .left)) = true then runs.sum - innerBefore (facePanel x.2.1 z e) hi' else innerBefore (facePanel x.2.1 z e) lo) + (innerBefore (facePanel x.2.1 z e) hi' - innerBefore (facePanel x.2.1 z e) lo) ≤ e.child.boundary.length := by
    rw [hsum]; split_ifs <;> omega
  have hvc : v ∈ e.child.boundary := by
    have h1 : (runs.sum - ((if (!decide (s = .left)) = true then runs.sum - innerBefore (facePanel x.2.1 z e) hi' else innerBefore (facePanel x.2.1 z e) lo) + a)) % runs.sum < e.child.boundary.length := by
      rw [hsum]; exact Nat.mod_lt _ (by omega)
    rw [hsl]
    change e.child.boundary[_]?.getD 0 ∈ _
    rw [List.getElem?_eq_getElem h1]; exact List.getElem_mem _
  -- the consumer works at or below the child
  obtain ⟨HT, hb, w, hw, hvw, -⟩ := id hC
  obtain ⟨d, hd, -⟩ := trace_pos N (here_named H)
  obtain ⟨da, hda, -⟩ := trace_pos N (here_named HT)
  have hold : P799.OldBoundary z.disk.boundary z.disk := old_at N H R.state le_rfl R.state
  have hn : v ∉ z.disk.boundary := P961.face_child_new R.peel hold R.step v hvc
  obtain ⟨t, h3, rfl⟩ := P1647.slot_of hvc
  have hAt := child_at hd R.event h3
  have hsp := P874.event_split R.exact.good R.peel
  obtain ⟨σ, hσ⟩ : ∃ σ, Under (child r.address σ) b := by
    rcases P1648.new_seen N.sit (births_of N.sit N.adm.unique) (here_named H) (here_named HT) R.state (hsp.child h3) hn hw hvw with ⟨rfl, h⟩ | h
    · exfalso
      obtain ⟨t', h6, h7⟩ := P1647.slot_of hvw
      obtain rfl := P656.sideNumber_injective h7
      exact Set.disjoint_left.1 hsp.disj h3 ((state_anti hd h R.succ hw).2 h6)
    · exact h
  obtain ⟨e', d', hd', he', k1, k2⟩ := below_birth hσ hda
  have h5 : t ∈ nameDarts x b := by
    obtain ⟨t', h6, h7⟩ := P1647.slot_of hvw
    rw [← P656.sideNumber_injective h7]
    exact st_sub hda T ⟨w, hw, h6⟩
  have hbs : birthStep x r.address σ = firstAt x P m (reqs c) i := by
    by_contra hne
    exact Set.disjoint_left.1 (at_disj hd hne) (k2 (k1 h5)) hAt
  obtain ⟨d0, hd0, -⟩ := under_some hσ hda
  have hdisk : d0.disk = e.child := by
    obtain ⟨c', e2, hc', he2, hde, -⟩ := P1648.birth_call hd0
    rw [hbs] at he2
    obtain rfl := Option.some.inj (R.event.symm.trans he2)
    rw [hde, P505.detachedCaller_disk]
  have hB : Busy c (child r.address σ) := by
    obtain ⟨j, r', h1, h2, h3, h4⟩ := hb
    exact ⟨j, r', h1, h2, h3, hσ.trans h4⟩
  obtain ⟨T1, j1, r1, hj1, ha1, -⟩ := hB.here N
  have h0 : ∀ ω ∈ P1629.Full.zero c x P m, ω (g 0) = 0 := by
    intro ω hω
    have hp : 0 < e.child.boundary.length := by omega
    have : g 0 = e.child.boundary[0] := by
      change e.child.boundary[(runs.sum - 0) % runs.sum]?.getD 0 = _
      rw [Nat.sub_zero, Nat.mod_self, List.getElem?_eq_getElem hp]; rfl
    rw [this]
    refine hω _ (.inr ⟨r1, List.mem_of_getElem? hj1, d0, by rw [ha1]; exact hd0, ?_⟩)
    rw [hdisk, List.getElem?_eq_getElem hp]
  have FD : Fair c x P m (cutd c + 2) (full e.child.boundary) := by
    have := rim_fair N hB hd0
    rw [hdisk] at this
    exact this.mono (by unfold cutd; omega)
  have Fg : Fair c x P m (cutd c + 2) (pre g runs.sum) := FD.congr (by change (runs.sum : ℤ) = _; rw [← hsum]; rfl) fun ω _ => total_back _ hsum ω
  have F1 := inns_front R.ring R.pos hle hlo (R.inLo.mono (Nat.le_add_right _ 2)) (R.inHi.mono (Nat.le_add_right _ 2)) Fg
  rw [e1] at hv ⊢
  obtain ⟨p, hp, G⟩ := back_place (D := e.child.boundary) (g := g) (fun q => by rw [hsum]) hun hv h0 (FD.mono (Nat.le_add_right _ 2)) F1
  rw [← hdisk] at hp G
  exact ((meet_rim N hd0 hp hC hσ).mono (show _ ≤ far c b + (reqs c).length + 9 by omega) |>.trans (G.mono (by unfold cutd; omega))).mono (by unfold deep; omega)

end pairFile

end CriticalFK.P1797
