import CriticalFK.P2228Seen
import CriticalFK.P1684Final

/-! P2228: **at the place where labels are made there is ONE constant** (on a rim up to multiples of its length): sweeps, the outer and the inner side of a slice,
the two sides of the central ring. So every working piece sees the labels of every creating port through one family of constants (`source_seenD`). -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P2228
open P1338
open I01 S08 P799 P965 P1645 P1647 P1514
open P873 (IsCentral)
open P865 (isRing firstAt_eq adm_of request_eq)
open P1345 (Sg)
open P1648 (Eater jump_vl outer_mem inner_mem ringTimes ring_times ring_side ring_state outer_one low0 act0 sg slot_rel slot_place fwd_rel back_rel central_ev
  central_read face_read rimB rimB_eq disk_inj inner_mono blue_rim red_rim inner_rim)

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {m : MosaicMarks} {n n' : S12.Address} {h : ℕ} {S : ℕ → List (ℕ × ℕ)}

/-- From labels on a rim. -/
theorem rimD_of (G : Good p ω h m) (A : RimOK p ω h m S n) {ρ : ℤ} (hρ : Sg ρ) {a : ℕ → ℤ} (ha : KK p ω h m n a) (ks : List ℤ)
    (hc : ∀ᶠ j in atTop, ∀ k d, Rel (rimB (p.finite j ω) n) (S j) k d → ∃ i ∈ ks, d = a j + i * rm p ω n j + ρ * k) : RimD p ω h m S n := by
  have Z := G.env.set
  refine ⟨A.live, ρ, hρ, _, (Fm.one Z A.here ha).lifts Z A.here (.const n 0) ks, ?_⟩
  filter_upwards [hc] with j hj d hd q v e h1 h2
  obtain ⟨i, hi, he⟩ := hj q e ⟨q, v, e, rfl, rfl, by rw [rimB_eq hd]; exact h1, h2⟩
  exact ⟨_, List.mem_flatMap.2 ⟨a, List.mem_singleton_self _, List.mem_map.2 ⟨i, hi, rfl⟩⟩, by rw [he]; ring⟩

/-- From labels on the slots. -/
theorem sideD_of (G : Good p ω h m) {t : MosaicTime} (A : Anch p ω h m S n t) {ρ : ℤ} (hρ : Sg ρ) {a : ℕ → ℤ} (ha : KK p ω h m n a)
    (hc : ∀ᶠ j in atTop, ∀ w, mosaicState (p.finite j ω) n (stp p ω h m n t j) = some w →
      (∀ s k d, Rel (w.frame.sideList s) (S j) k d → d = a j + ρ * (dir s * (1 + k))) ∧
      (∀ d, Has (S j) w.frame.active d → ∃ s, d = a j + ρ * (dir s * (1 + ((w.frame.sideList s).length : ℕ)))) ∧
      ∀ d, Has (S j) w.frame.target d → d = a j) : SideD p ω h m S n t := by
  have hn : Here p ω n := A.live.mono fun _ ⟨d, _, h, _⟩ => ⟨d, h⟩
  refine ⟨A.cut, A.live, A.old, ρ, hρ, [a], .one G.env.set hn ha, ?_⟩
  filter_upwards [hc] with j hj w hw v e hv
  obtain ⟨h1, h2, h3⟩ := hj w hw
  refine ⟨fun s q hq => ⟨a, List.mem_singleton_self _, h1 s q e ⟨q, v, e, rfl, rfl, hq, hv⟩⟩, fun ha => ?_, fun ha => ⟨a, List.mem_singleton_self _, h3 e ⟨e, rfl, ha ▸ hv⟩⟩⟩
  obtain ⟨s, hs⟩ := h2 e ⟨e, rfl, ha ▸ hv⟩
  exact ⟨s, a, List.mem_singleton_self _, hs⟩

/-- **After a sweep.** -/
theorem sweep_sideD (G : Good p ω h m) {i0 : ℕ} {t u : MosaicTime} (hi : (mosaicRequests h)[i0]? = some (.sweep n t u)) (s0 : F14.Side) :
    SideD p ω h m (fun j => newLabels (p.finite j ω) (p.scale j) h m n t u s0) n u := by
  have E := G.env
  have cu : IsCut h n u := .sweep_last (List.mem_of_getElem? hi)
  have hd : dir s0 * dir s0 = 1 := by cases s0 <;> rfl
  refine sideD_of G (sweep_anch E hi s0) (ρ := -dir s0) (by cases s0 <;> simp [dir, Sg])
    (a := fun j => sideLen (p.finite j ω) n (stp p ω h m n u j) s0 + 1) ((cls E.set n).addc (seen_len cu s0) 1) ?_
  filter_upwards [sweep_states E hi] with j ⟨d, x, w, h1, h2, h3, h4, h5⟩ w' hw
  cases h4.symm.trans hw
  obtain ⟨-, k1, k2, k3⟩ := sweep_side h1 h2 h5.le h3 h4 s0 (newLabels_eq h3 h4)
  refine ⟨fun s k d hr => ?_, fun d hd' => ⟨s0, ?_⟩, fun d hd => (k3 d hd).elim⟩
  · obtain ⟨rfl, -, -, h⟩ := (k1 s k d).1 hr
    rw [h]; linear_combination (1 + k) * hd
  · obtain ⟨rfl, -⟩ := (k2 d).1 hd'
    rw [sideLen_eq h4]; linear_combination (1 + ((w.frame.sideList s0).length : ℤ)) * hd

/-- One sample: the outer labels after the step lie on one line. -/
theorem outer_line {k : ℕ+} {M : ST1.Decorated k} {w : PeelState M} (hw : w.Valid) {S : List (ℕ × ℕ)} {s : F14.Side} {N lo hi : ℕ} (h1 : lo ≤ hi) (h2 : hi ≤ N) (h3 : 2 ≤ N)
    (h4 : N ≤ (w.frame.sideList s).length + 2) (ha : w.disk.boundary[act0 s N]? = some w.frame.active)
    (hr : ∀ k d, Rel w.disk.boundary S k d → max (low0 s N lo hi : ℤ) 1 - 1 ≤ k ∧ k < (low0 s N lo hi : ℤ) + (hi - lo : ℕ) - 1 ∧ d = 1 - (low0 s N lo hi : ℤ) + 1 * k) :
    let a : ℤ := 1 - (low0 s N lo hi : ℤ) + act0 s N - dir s * (1 + (w.frame.sideList s).length)
    (∀ s' k d, Rel (w.frame.sideList s') S k d → d = a + 1 * (dir s' * (1 + k))) ∧
    (∀ d, Has S w.frame.active d → ∃ s, d = a + 1 * (dir s * (1 + ((w.frame.sideList s).length : ℕ)))) ∧ ∀ d, Has S w.frame.target d → d = a := by
  intro a
  have hL := (slot_place hw ha).1
  refine ⟨fun s' k d hk => ?_, fun d hd => ⟨s, ?_⟩, fun d hd => ?_⟩
  · obtain ⟨⟨h5, h6⟩, h7⟩ := (slot_rel hw ha s' k d).1 hk
    rcases h5 with h5 | h5 | h5 <;> have h5 := hr _ _ h5 <;> clear hr hk <;> cases s <;> cases s' <;>
      simp only [a, act0, low0, sg, dir, SlotFrame.sideList, reduceCtorEq, ite_true, ite_false] at h4 hL h5 h7 ⊢ <;> omega
  · have h5 := hr _ _ ((rel_at ha).2 hd)
    simp only [a]; rw [h5.2.2]; ring
  · obtain ⟨-, -, q, h16, h17⟩ := slot_place hw ha
    have h5 := hr _ _ ((rel_at h16).2 hd)
    clear hr
    rcases h17 with h17 | h17 <;> cases s <;>
      simp only [a, act0, low0, dir, SlotFrame.sideList, reduceCtorEq, ite_true, ite_false] at h4 hL h5 h17 ⊢ <;> omega

/-- **The outer side of a slice**, just after its jump. -/
theorem outer_sideD (G : Good p ω h m) {i : ℕ} {r : MosaicRequest} (hi : (mosaicRequests h)[i]? = some r) (hr : isRing r = true) :
    SideD p ω h m (fun j => chartInterface (p.finite j ω) (p.scale j) h m (i, true, 0)) r.address (.afterJump i) := by
  have E := G.env
  have hj := (P865.ring_jump hr).1
  have C := cls E.set r.address
  obtain ⟨s, hs⟩ := ring_side E hi hr
  obtain ⟨c1, c2, hcut⟩ := ring_times (m := m) hi hr
  have ca : IsCut h r.address (.afterJump i) := .after hi rfl hj
  have A : ∀ᶠ j in atTop, ∃ N : ℕ, ∃ x e runs, jumpAt (p.finite j ω) (p.scale j) h m r.address i x e ∧
      mosaicState (p.finite j ω) r.address (stp p ω h m r.address (.afterJump i) j) = some e.after ∧ e.step = .face s runs ∧ N = runs.length ∧ e.after.Valid ∧
      (e.after.frame.sideList s).length + 2 = (x.frame.sideList s).length + N ∧ 2 ≤ N ∧
      ⌊(N : ℝ) * mosaicTime m (ringTimes r).1⌋₊ ≤ ⌊(N : ℝ) * mosaicTime m (ringTimes r).2⌋₊ ∧ ⌊(N : ℝ) * mosaicTime m (ringTimes r).2⌋₊ ≤ N ∧
      e.after.disk.boundary[act0 s N]? = some e.after.frame.active ∧
      ∀ k d, Rel e.after.disk.boundary (chartInterface (p.finite j ω) (p.scale j) h m (i, true, 0)) k d →
        max (low0 s N ⌊(N : ℝ) * mosaicTime m (ringTimes r).1⌋₊ ⌊(N : ℝ) * mosaicTime m (ringTimes r).2⌋₊ : ℤ) 1 - 1 ≤ k ∧
        k < (low0 s N ⌊(N : ℝ) * mosaicTime m (ringTimes r).1⌋₊ ⌊(N : ℝ) * mosaicTime m (ringTimes r).2⌋₊ : ℤ) +
          (⌊(N : ℝ) * mosaicTime m (ringTimes r).2⌋₊ - ⌊(N : ℝ) * mosaicTime m (ringTimes r).1⌋₊ : ℕ) - 1 ∧
        d = 1 - (low0 s N ⌊(N : ℝ) * mosaicTime m (ringTimes r).1⌋₊ ⌊(N : ℝ) * mosaicTime m (ringTimes r).2⌋₊ : ℤ) + 1 * k := by
    filter_upwards [ring_state E hi hr, E.set.legal.at hi, hs] with j ⟨d, x, e, s', runs, h1, h2, h3, h4, h5, h6, h7, h8⟩ hv h9
    obtain ⟨runs', h11⟩ := h9 x e h3
    cases h7.symm.trans h11
    have hw := valid_state h1 h2 h5
    obtain ⟨-, f1, -⟩ := face_eats h1 h2 h3.1 h3.2 h7 (by omega)
    obtain ⟨k1, k2, k3, k4, k5, k6⟩ := outer_one hi hr hv h1 h2 h3 h7 (by omega) hw h4
    rw [hcut] at k1 k2 k5
    exact ⟨runs.length, x, e, runs, h3, h5, h7, rfl, hw, f1, by omega, k1, k2, k3, fun k d hk => (k5 k d).1 hk⟩
  obtain ⟨N, A⟩ := A.choice
  have hNj : ∀ᶠ j in atTop, ∃ x e runs, jumpAt (p.finite j ω) (p.scale j) h m r.address i x e ∧ e.step = .face s runs ∧ N j = runs.length := by
    filter_upwards [A] with j ⟨x, e, runs, h3, _, h5, h6, _⟩; exact ⟨x, e, runs, h3, h5, h6⟩
  have Lbef := seen_len (p := p) (ω := ω) (m := m) (.before hi rfl hj) s
  have Laft := seen_len (p := p) (ω := ω) (m := m) ca s
  have kN : KK p ω h m r.address fun j => (N j : ℤ) := by
    refine C.congr (C.addc (C.sub Laft Lbef) 2) ?_
    filter_upwards [A] with j ⟨x, e, runs, h3, h4, _, _, _, h8, _⟩
    rw [sideLen_eq h4, sideLen_eq h3.1]; omega
  have kt : ∀ t, RingCut h i r.address t → KK p ω h m r.address fun j => (⌊(N j : ℝ) * mosaicTime m t⌋₊ : ℤ) := fun t ht =>
    C.congr (C.sub (C.add Lbef kN) (seen_slice E.set ht hNj)) (.of_forall fun j => by simp only [lowAt]; rw [low_self]; ring)
  have kb : KK p ω h m r.address fun j => 1 - (low0 s (N j) ⌊(N j : ℝ) * mosaicTime m (ringTimes r).1⌋₊ ⌊(N j : ℝ) * mosaicTime m (ringTimes r).2⌋₊ : ℤ) + act0 s (N j) := by
    cases s with
    | left => exact C.congr (C.sub (C.const 1) (kt _ c1)) (.of_forall fun j => by simp [low0, act0])
    | right =>
      refine C.congr (C.sub (kt _ c2) (C.const 1)) ?_
      filter_upwards [A] with j ⟨x, e, runs, _, _, _, _, _, _, h9, _, h, _⟩
      simp only [low0, act0, reduceCtorEq, ite_false]; omega
  refine sideD_of G (P1648.outer_anch E hi hr) (.inl rfl) (C.sub kb (C.sgn (C.addc Laft 1) (P1345.dir_sg s))) ?_
  filter_upwards [A] with j ⟨x, e, runs, _, h4, _, _, h7, h8, h9, h10, h11, h12, h13⟩ w' hw
  cases h4.symm.trans hw
  have := outer_line h7 h10 h11 h9 (by omega) h12 h13
  rw [sideLen_eq h4]
  simpa only [add_comm (1 : ℤ)] using this

section central
variable (G : Good p ω h m) {i : ℕ} {a b : MosaicTime} (hi : (mosaicRequests h)[i]? = some (.central a b))
include G hi

theorem blue_rimD : RimD p ω h m (fun j => chartInterface (p.finite j ω) (p.scale j) h m (i, true, 0)) [] := by
  have E := G.env
  refine rimD_of G (blue_rim E hi).1 (.inl rfl) (a := fun j => -(⌊(palmBlue (p.finite j ω) : ℝ) * mosaicTime m a⌋₊ : ℤ))
    ((cls E.set []).neg (seen_blue E.set (List.mem_of_getElem? hi) (.inl rfl))) [0] ?_
  filter_upwards [central_ev E hi, E.set.legal.at hi] with j ⟨pair, d, d', hp, g1, g2, g3, g4, g5, g6⟩ hv k e hk
  obtain ⟨k1, k2, k3, -⟩ := central_read hi hv hp
  rw [rimB_eq g1] at hk
  have hle : ⌊(palmBlue (p.finite j ω) : ℝ) * mosaicTime m b⌋₊ ≤ d.disk.boundary.length := by
    rw [P656.boundary_length, g2, (P874.central_split _ hp).2.1]; exact k2
  exact ⟨0, List.mem_singleton_self _, by rw [((fwd_rel (P656.boundary_nodup _ (disk_inj g1 g3)) hle (by rw [g2]; exact k3) k e).1 hk).2.2]; ring⟩

theorem red_rimD : RimD p ω h m (fun j => chartInterface (p.finite j ω) (p.scale j) h m (i, true, 1)) [0] := by
  have E := G.env
  refine rimD_of G (red_rim E hi).1 (.inr rfl)
    (a := fun j => (palmRed (p.finite j ω) : ℤ) - innerBefore (centralPanel (p.finite j ω)) ⌊(palmBlue (p.finite j ω) : ℝ) * mosaicTime m a⌋₊)
    (seen_red E.set (List.mem_of_getElem? hi) (.inl rfl)) [0, -1] ?_
  filter_upwards [central_ev E hi, E.set.legal.at hi, palm_blue E.set.ready] with j ⟨pair, d, d', hp, g1, g2, g3, g4, g5, g6⟩ hv hb k e hk
  obtain ⟨k1, k2, -, k3, -⟩ := central_read hi hv hp
  rw [rimB_eq g4] at hk
  rcases (back_rel (P656.boundary_nodup _ (disk_inj g4 g6)) (by rw [P656.boundary_length, g5, (P874.central_split _ hp).2.2.1]) ((inner_mono _ k2).trans hb.2.2.le)
    (by rw [g5]; exact k3) k e).1 hk with h | h
  · exact ⟨0, .head _, by rw [h.2.2]; ring⟩
  · exact ⟨-1, .tail _ (.head _), by simp only [rm]; rw [hb.2.1]; omega⟩
end central

/-- **The inner side of a slice**, on the rim of the inside. -/
theorem inner_rimD (G : Good p ω h m) {i : ℕ} {r : MosaicRequest} (hi : (mosaicRequests h)[i]? = some r) (hr : isRing r = true) (hn' : Named (mosaicRequests h) n')
    (hb : ∀ᶠ j in atTop, ∃ x e, BornAt (p.finite j ω) (p.scale j) h m r.address n' i x e) :
    RimD p ω h m (fun j => chartInterface (p.finite j ω) (p.scale j) h m (i, true, 1)) n' := by
  have E := G.env
  have C := cls E.set n'
  obtain ⟨s, hs⟩ := ring_side E hi hr
  obtain ⟨c1, c2, hcut⟩ := ring_times (m := m) hi hr
  have ok := inner_rim E hi hr hn' hb
  have A : ∀ᶠ j in atTop, ∃ q : ℕ × ℕ, ∃ z e runs, BornAt (p.finite j ω) (p.scale j) h m r.address n' i z e ∧ e.step = .face s runs ∧
      (runs.sum : ℤ) = rimLen (p.finite j ω) n' ∧
      q.1 = innerBefore (facePanel (p.finite j ω).2.1 z e) ⌊(runs.length : ℝ) * mosaicTime m (ringTimes r).1⌋₊ ∧
      q.2 = innerBefore (facePanel (p.finite j ω).2.1 z e) ⌊(runs.length : ℝ) * mosaicTime m (ringTimes r).2⌋₊ ∧
      q.2 ≤ runs.sum ∧ q.1 ≤ q.2 ∧ (rimB (p.finite j ω) n').Nodup ∧ (rimB (p.finite j ω) n').length = runs.sum ∧
      chartInterface (p.finite j ω) (p.scale j) h m (i, true, 1) = (arc (rimB (p.finite j ω) n') (fun k => (runs.sum - k) % runs.sum)
        (if s = .left then q.1 else runs.sum - q.2) (if s = .left then q.2 else runs.sum - q.1)).zipIdx := by
    filter_upwards [hb, hs, E.set.legal.at hi, trace_pos E hn'] with j ⟨z, e, h1⟩ h2 hv ⟨c, h3, h4⟩
    obtain ⟨runs, h5⟩ := h2 z e h1.1
    obtain ⟨z', e', s', runs', k1, k2, k3, k4, k5, -, k6, -⟩ := face_read hi hr hv
    cases h1.1.1.symm.trans k1.1; cases h1.1.2.symm.trans k1.2
    cases h5.symm.trans k3
    obtain ⟨-, hc⟩ := h1
    obtain ⟨c0, hc0, hc⟩ := hc
    cases h3.symm.trans hc
    have hd : (detachedCaller (p.finite j ω).2.1 c0 e).disk = e.child := P505.detachedCaller_disk _ _ _
    have hsum := ((step_lengths k1.1 k1.2).2 s runs h5).1
    have hall := (P1646.Gap5_of.2 _ _ _ z e s runs k1.1 k1.2 h5).2.1
    rw [hcut] at k4 k5 k6
    refine ⟨(_, _), z, e, runs, ⟨k1, c0, hc0, hc⟩, h5, ?_, rfl, rfl, (inner_mono _ k5).trans hall.le, inner_mono _ k4.le, ?_, ?_, ?_⟩
    · rw [rimLen_eq hc, hd, hsum]
    · rw [rimB_eq hc]; exact P656.boundary_nodup _ (disk_inj hc h4)
    · rw [rimB_eq hc, P656.boundary_length, hd, hsum]
    · rw [rimB_eq hc, hd]; exact k6
  obtain ⟨q, A⟩ := A.choice
  have k1 : KK p ω h m n' fun j => (rm p ω n' j : ℤ) - (q j).1 := by
    refine seen_ring E.set c1 ?_
    filter_upwards [A] with j ⟨z, e, runs, h1, h2, h3, h4, _⟩
    exact ⟨z, e, s, runs, h1, h2, by simp only [rm]; rw [← h3, h4]⟩
  have k2 : KK p ω h m n' fun j => (rm p ω n' j : ℤ) - (q j).2 := by
    refine seen_ring E.set c2 ?_
    filter_upwards [A] with j ⟨z, e, runs, h1, h2, h3, _, h4, _⟩
    exact ⟨z, e, s, runs, h1, h2, by simp only [rm]; rw [← h3, h4]⟩
  refine rimD_of G ok (.inr rfl) (a := fun j => if s = .left then rm p ω n' j - (q j).1 else (q j).2) ?_ [0, -1] ?_
  · by_cases h0 : s = .left
    · simp only [h0, ite_true]; exact k1
    · simp only [h0, ite_false]; exact C.congr (C.sub (seen_rim E.set ok.here) k2) (.of_forall fun j => by simp only [rm]; ring)
  filter_upwards [A] with j ⟨z, e, runs, _, _, h3, _, _, h6, h7, h8, h9, h10⟩ k e' hk
  rcases (back_rel h8 h9 (by split_ifs <;> omega) h10 k e').1 hk with h | h
  · refine ⟨0, .head _, ?_⟩
    rw [h.2.2]; simp only [rm, ← h3]
    by_cases h0 : s = .left
    · simp only [h0, ite_true]; ring
    · simp only [h0, ite_false]; omega
  · refine ⟨-1, .tail _ (.head _), ?_⟩
    obtain ⟨h11, h12, h13⟩ := h
    simp only [rm, ← h3]
    by_cases h0 : s = .left
    · simp only [h0, ite_true] at h11 ⊢; omega
    · simp only [h0, ite_false] at h11 ⊢; omega

end CriticalFK.P2228
