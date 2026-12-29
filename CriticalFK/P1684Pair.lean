import CriticalFK.P1684Make

/-! P1684: a created slot and its consumer are near, for sweeps and for designated rings. -/
noncomputable section
open Set
open scoped Classical BigOperators
namespace CriticalFK.P1684
open I01 S03 P872 P873 P875 P1514 P1683 P965
open P865 hiding reqs

variable {c : FiniteChartCode} {x : PalmSample} {P : ℝ} {m : MosaicMarks} {b : S12.Address} {i T v a : ℕ} {X : Crd}

/-- Depth from the list of the source to the consumer. -/
def deep (c : FiniteChartCode) (b : S12.Address) : ℕ := far c b + dep c + (reqs c).length + 12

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
  have h0 : ∀ ω ∈ P1630.even c x P m, ω (g 0) = 0 := by
    intro ω hω
    have hp : 0 < e.child.boundary.length := by omega
    have : g 0 = e.child.boundary[0] := by
      change e.child.boundary[(runs.sum - 0) % runs.sum]?.getD 0 = _
      rw [Nat.sub_zero, Nat.mod_self, List.getElem?_eq_getElem hp]; rfl
    rw [this]
    refine hω.1 _ (.inr ⟨r1, List.mem_of_getElem? hj1, d0, by rw [ha1]; exact hd0, ?_⟩)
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

end CriticalFK.P1684
