import CriticalFK.P1989Jump
import CriticalFK.P1649Slice

/-! P1989: the outer side of a slice of a ring is an interval on one side of the caller just after the jump. The text of `P1649Slice` with changing
marks; the cuts are readings (`Seen.slice`). -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1989
open I01 S08 P965 P873 P872 P865 P1514 P1649
open P1893 (Seen LooseSharp Loose)
open P1302 (callers readsTarget)
open P1981 (Env)

variable {c : FiniteChartCode} {Q : ℕ → ℝ} {M : ℕ → MosaicMarks} {X : ℕ → PalmSample} {n : S12.Address}

theorem seen_min (C : Ctx c Q M X) (hn : n ∈ callers c) {y y' : ℕ → ℤ} (H : Seen c Q M X n y) (H' : Seen c Q M X n y') : Seen c Q M X n fun j => min (y j) (y' j) := by
  rcases C.le hn H H' with e | e
  · exact seen_of H (e.mono fun j e => min_eq_left e)
  · exact seen_of H' (e.mono fun j e => min_eq_right (not_le.1 e).le)

theorem seen_max (C : Ctx c Q M X) (hn : n ∈ callers c) {y y' : ℕ → ℤ} (H : Seen c Q M X n y) (H' : Seen c Q M X n y') : Seen c Q M X n fun j => max (y j) (y' j) := by
  rcases C.le hn H H' with e | e
  · exact seen_of H' (e.mono fun j e => max_eq_right e)
  · exact seen_of H (e.mono fun j e => max_eq_left (not_le.1 e).le)

/-- The state, the step and the state after it, at a ring which is read. -/
theorem ring_state (E : Env c Q M X) {i : ℕ} {r : MosaicRequest} (hi : (mosaicRequests c.key.requests)[i]? = some r) (hr : isRing r = true) :
    ∀ᶠ j in atTop, ∃ d z e s runs, mosaicCaller (X j) r.address = some d ∧ 0 < (mosaicTrace (X j) r.address).length ∧
    P965.jumpAt (X j) (Q j) c.key.requests (M j) r.address i z e ∧ IsPeelEvent (X j).2.1 z e ∧
    mosaicState (X j) r.address (stp c Q M X r.address (.afterJump i) j) = some e.after ∧
    stp c Q M X r.address (.afterJump i) j = stp c Q M X r.address (.beforeJump i) j + 1 ∧ e.step = .face s runs ∧ 3 ≤ runs.length := by
  have hj := (ring_jump hr).1
  filter_upwards [P1981.jump_facts E hi rfl hj, P1981.ring_big E hi rfl hj hr 3] with j ⟨d, z, e, k3, k4, k6, k5, _⟩ hb
  obtain ⟨z1, e1, s, runs, k5', -, k7, -⟩ := P1648.face_read hi hr (P1981.legal (E.draft j) hi)
  cases k5.1.symm.trans k5'.1; cases k5.2.symm.trans k5'.2
  obtain ⟨z', hz', hpe, -, -, k8⟩ := step_data k3 k5.2
  cases k5.1.symm.trans hz'
  have k9 := P1981.after_stp E hi rfl hj j
  exact ⟨d, z, e, s, runs, k3, k4, k5, hpe, (congrArg _ k9).trans k8, k9, k7, hb z e s runs k5 k7⟩

/-- **The outer sides of the slices.** -/
theorem outer (E : Env c Q M X) {i : ℕ} {r : MosaicRequest} (hi : (mosaicRequests c.key.requests)[i]? = some r) (hr : isRing r = true) :
    Good c Q M X (lab c Q M X i true 0) := by
  have hj := (ring_jump hr).1
  have C := ctx_of E
  have hr' : readsTarget c r.address := P1981.reads_jump hi hj
  have hn := P1981.reads_mem hr'
  have c0 : IsCut c.key.requests r.address (.beforeJump i) := .before hi rfl hj
  have ca : IsCut c.key.requests r.address (.afterJump i) := .after hi rfl hj
  obtain ⟨s, hs⟩ := P1981.ring_side E hi rfl hj hr
  obtain ⟨c1, c2, -⟩ := P1648.ring_times (m := M 0) hi hr
  have hcut : ∀ j, cuts (M j) r = _ := fun j => (P1648.ring_times (m := M j) hi hr).2.2
  have G : ∀ᶠ j in atTop, ∃ q : ℕ × ℕ × ℕ, ∃ z e runs, jumpAt (X j) (Q j) c.key.requests (M j) r.address i z e ∧ e.step = .face s runs ∧ q.1 = runs.length ∧
      q.2.1 = ⌊(q.1 : ℝ) * mosaicTime (M j) (P1648.ringTimes r).1⌋₊ ∧ q.2.2 = ⌊(q.1 : ℝ) * mosaicTime (M j) (P1648.ringTimes r).2⌋₊ ∧
      q.2.1 < q.2.2 ∧ q.2.2 ≤ q.1 ∧ 3 ≤ q.1 ∧ mosaicState (X j) r.address (stp c Q M X r.address (.afterJump i) j) = some e.after ∧ e.after.Valid ∧
      sideLen (X j) r.address (stp c Q M X r.address (.afterJump i) j) s + 2 =
        sideLen (X j) r.address (stp c Q M X r.address (.beforeJump i) j) s + q.1 ∧
      e.after.disk.boundary[P1648.act0 s q.1]? = some e.after.frame.active ∧
      P1648.act0 s q.1 ≤ sideLen (X j) r.address (stp c Q M X r.address (.afterJump i) j) .right ∧
      lab c Q M X i true 0 j = (e.after.disk.boundary.drop (max (if s = .left then q.2.1 else q.1 - q.2.2) 1 - 1)).take
        ((if s = .left then q.2.1 else q.1 - q.2.2) + (q.2.2 - q.2.1) - 1 - (max (if s = .left then q.2.1 else q.1 - q.2.2) 1 - 1)) := by
    filter_upwards [ring_state E hi hr, legal_at E hi, hs] with j ⟨d, z, e, s', runs, h1, h2, h3, h4, h5, h6, h7, h8⟩ hv h9
    obtain ⟨runs', h10⟩ := h9 z e h3
    cases h7.symm.trans h10
    have hw := P1647.valid_state h1 h2 h5
    obtain ⟨-, f1, -⟩ := P1647.face_eats h1 h2 h3.1 h3.2 h7 (by omega)
    obtain ⟨-, -, k3, k4, -⟩ := P1648.outer_one hi hr hv h1 h2 h3 h7 (by omega) hw h4
    obtain ⟨z', e', s', runs', k1, k2, k5, k6, k7, ⟨ρ, hρ, k8⟩, -⟩ := P1648.face_read hi hr hv
    cases h3.1.symm.trans k1.1; cases h3.2.symm.trans k1.2
    cases h7.symm.trans k5
    rw [hcut] at k6 k7 k8
    dsimp only at k6 k7 k8
    obtain ⟨lo, hlo⟩ : ∃ lo : ℕ, lo = ⌊(runs.length : ℝ) * mosaicTime (M j) (P1648.ringTimes r).1⌋₊ := ⟨_, rfl⟩
    obtain ⟨hh, hhh⟩ : ∃ hh : ℕ, hh = ⌊(runs.length : ℝ) * mosaicTime (M j) (P1648.ringTimes r).2⌋₊ := ⟨_, rfl⟩
    rw [← hlo, ← hhh] at k6 k8
    rw [← hhh] at k7
    have e1 := P1647.sideLen_eq h5
    have e0 := P1647.sideLen_eq h3.1
    have hL : e.after.frame.left.length + e.after.frame.right.length + 2 = e.after.disk.boundary.length := (P1648.slot_place hw k3).1.symm
    refine ⟨(runs.length, lo, hh), z, e, runs, h3, h7, rfl, hlo, hhh, k6, k7, h8, h5, hw, ?_, k3, ?_, ?_⟩
    · rw [show sideLen (X j) r.address (stp c Q M X r.address (.afterJump i) j) s = _ from e1 s,
        show sideLen (X j) r.address (stp c Q M X r.address (.beforeJump i) j) s = _ from e0 s]
      omega
    · rw [show sideLen (X j) r.address (stp c Q M X r.address (.afterJump i) j) .right = _ from e1 .right]; exact k4
    · rw [lab, k8, ← outer_list hρ ?_]
      · by_cases h0 : s = .left
        · simp only [h0, ite_true]
        · simp only [h0, ite_false]
      · cases s <;> simp only [SlotFrame.sideList, reduceCtorEq, ite_true, ite_false] at f1 ⊢ <;> omega
  obtain ⟨q, G⟩ := G.choice
  have hNj : ∀ᶠ j in atTop, ∃ z e runs, jumpAt (X j) (Q j) c.key.requests (M j) r.address i z e ∧ e.step = .face s runs ∧ (q j).1 = runs.length :=
    G.mono fun j ⟨z, e, runs, h1, h2, h3, _⟩ => ⟨z, e, runs, h1, h2, h3⟩
  have kN := P1981.seen_ring_len E hi rfl hj hNj
  -- the depths of the two cuts
  have cut : ∀ t, RingCut c.key.requests i r.address t → ∀ v : ℕ → ℕ, (∀ᶠ j in atTop, v j = ⌊((q j).1 : ℝ) * mosaicTime (M j) t⌋₊) →
      Seen c Q M X r.address fun j => (v j : ℤ) := by
    intro t ht v hv
    exact seen_of (P1981.seen_cut E hi rfl hj ht hNj) (hv.mono fun j h => by rw [h])
  have u1 : ∀ᶠ j in atTop, (q j).2.1 = ⌊((q j).1 : ℝ) * mosaicTime (M j) (P1648.ringTimes r).1⌋₊ ∧ (q j).2.1 ≤ (q j).1 := by
    filter_upwards [G] with j ⟨_, _, _, _, _, _, h, _, h1, h2, _⟩; exact ⟨h, by omega⟩
  have u2 : ∀ᶠ j in atTop, (q j).2.2 = ⌊((q j).1 : ℝ) * mosaicTime (M j) (P1648.ringTimes r).2⌋₊ ∧ (q j).2.2 ≤ (q j).1 := by
    filter_upwards [G] with j ⟨_, _, _, _, _, _, _, h, h1, h2, _⟩; exact ⟨h, h2⟩
  have k1 := cut _ c1 (fun j => (q j).2.1) (u1.mono fun _ h => h.1)
  have k2 := cut _ c2 (fun j => (q j).2.2) (u2.mono fun _ h => h.1)
  by_cases h0 : s = .left
  · subst h0
    refine Good.side C hr' ca .left (A := fun j => ((max (q j).2.1 1 - 1 : ℕ) : ℤ)) (B := fun j => (((q j).2.2 - 1 : ℕ) : ℤ))
      (seen_of (seen_add (seen_max C hn k1 (.const _ 1)) (-1)) ?_) (seen_of (seen_add k2 (-1)) ?_) ?_ ?_
    · exact .of_forall fun j => by omega
    · filter_upwards [G] with j ⟨_, _, _, _, _, _, _, _, h1, h2, h3, _⟩; omega
    · filter_upwards [G] with j ⟨_, _, _, _, _, _, _, _, h1, h2, h3, _, _, h4, _⟩; omega
    · filter_upwards [G] with j ⟨_, e, _, _, _, _, _, _, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
      rw [h9, ite_eq_left rfl, show (q j).2.1 + ((q j).2.2 - (q j).2.1) - 1 = (q j).2.2 - 1 by omega]
      exact left_reads h4 h5 h7 (by omega)
  · obtain rfl : s = .right := side_right h0
    have K : Good c Q M X fun j => (lab c Q M X i true 0 j).reverse := by
      refine Good.side C hr' ca .right (A := fun j => ((q j).2.1 : ℤ)) (B := fun j => Min.min ((q j).2.2 : ℤ) ((q j).1 - 1))
        k1 (seen_min C hn k2 (kN.sub (.const _ 1))) ?_ ?_
      · filter_upwards [G] with j ⟨_, _, _, _, _, _, _, _, h1, h2, h3, _, _, h4, _⟩; omega
      · filter_upwards [G] with j ⟨_, e, _, _, _, _, _, _, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
        rw [h9, ite_eq_right (by simp)]
        simp only [P1648.act0, reduceCtorEq, ite_false] at h7 h8
        have := right_reads h4 h5 h7 h8 (a := max ((q j).1 - (q j).2.2) 1 - 1) (b := (q j).1 - (q j).2.2 + ((q j).2.2 - (q j).2.1) - 1) (by omega) (by omega)
        convert this using 1 <;> omega
    exact K.reverse.congr (.of_forall fun j => (List.reverse_reverse _).symm)

end CriticalFK.P1989
