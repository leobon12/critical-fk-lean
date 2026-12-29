import CriticalFK.P2247Input

/-! P2247: a ring uses up the active slot, at its first letter (`root_out`, `root_in`). -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2247
open I01 S03 P1856 P2051 P2129
open P865 (request_eq isRing jump_before ring_jump)
variable {S : Scene}

section ring
variable {k i : ℕ} {r : MosaicRequest}

/-- The slice in the words of its loop. -/
theorem ring_read' (hF : S.Fit) (H : Num S k i r) (hr : isRing r = true) : ∃ (z : PeelState S.map) (e : PeelEvent S.map) (s : F14.Side) (runs : List ℕ) (δ : Fin (runWord s runs).length → Bool → TutteSide S.map) (A : TutteSide S.map)
    (J : List (Fin (runWord s runs).length)), mosaicState S.real.sample r.address (pc S i r).first = some z ∧ (mosaicTrace S.real.sample r.address)[(pc S i r).first]? = some e ∧
      P2128.Go S.real.sample.2.1 z e ∧ e.step = .face s runs ∧ P2128.Ringed S.real.sample.2.1 z e s runs δ A ∧ J.Pairwise (· < ·) ∧
      (∀ n b t, S.flag (k,n,b) = some t ↔ ∃ j, J[n]? = some j ∧ δ j (b != P2128.rw' s runs j) = .inl t) ∧ (∀ j, j.val = 0 → (j ∈ J ↔ (pc S i r).holdsRoot)) ∧
      (pc S i r).inputs = if (pc S i r).holdsRoot then z.freshSides (e.after.disk.boundary ++ e.child.boundary) else [] := by
  have hV := (adm hF).valid i r H.2
  obtain ⟨z, e, s, runs, a1, a2, G, a3, a4, a5, a6, a7, a8, a9⟩ := ring_piece hF H.piece (by rw [request_eq]; exact hr)
  rw [request_eq] at a1 a2 a3
  obtain ⟨z', e', j1, j2, j3, j4⟩ := jump_before H.2 (ring_jump hr).1 hV
  cases a1.symm.trans j1
  cases a2.symm.trans j2
  obtain ⟨δ, A, R⟩ := P2128.ringed_of G a4
  refine ⟨z, e, s, runs, δ, A, P2128.cutOf (P2128.fb s runs) (pc S i r).outerStart (pc S i r).outerStop, a1, a2, G, a4, R, P2128.cut_sorted _ _, fun n b t => ?_, fun j hj => ?_, ?_⟩
  · rw [← P2128.fl_ring R.loop]
    have : S.flag (k,n,b) = P2128.fl (P2128.rawSides (pc S i r)) n b := P2128.flag_piece H.piece n b
    rw [this, a9, a8, R.panel, P2128.sides_panel R.loop]; rfl
  · rw [P2128.mem_cut]
    unfold MosaicPiece.holdsRoot
    rw [request_eq]
    cases r <;> simp only [isRing, Bool.false_eq_true] at hr
    · rename_i x ε
      obtain ⟨o1, o2⟩ := P1514.ring_outer rfl hV a2 a4
      have o1 : (pc S i (.face x ε)).outerStart = 0 := by rw [o1]; simp [P1514.cuts]
      have o2 : (pc S i (.face x ε)).outerStop = runs.length := by rw [o2]; simp [P1514.cuts]
      rw [o1, o2]
      have := P2128.word_le j; have := P2128.word_pos j
      refine iff_of_true ⟨Nat.zero_le _, ?_⟩ trivial
      rw [P2128.fb_eq]; split_ifs <;> omega
    · dsimp only
      rw [a8, R.panel]
      constructor
      · intro h; exact ⟨j, hj, h⟩
      · rintro ⟨j', h1, h2⟩
        obtain rfl : j' = j := Fin.ext (h1.trans hj.symm)
        exact h2
  · unfold MosaicPiece.inputs
    rw [request_eq, show (pc S i r).before = _ from j3, show (pc S i r).events = _ from j4]
    cases r <;> simp only [isRing, Bool.false_eq_true] at hr <;> rfl

/-- The letter at the root. -/
theorem root_letter {z : PeelState S.map} {e : PeelEvent S.map} {s : F14.Side} {runs : List ℕ} {δ A} (R : P2128.Ringed S.real.sample.2.1 z e s runs δ A) {j} (hj : j.val = 0) {b} {t : Fl S} (h : δ j b = .inl t) :
    label S (opp S t) = z.frame.active := by
  have hw : (runWord s runs)[j] = true := by
    have := P2128.word_first (s := s) (runs := runs) (hj ▸ j.isLt)
    simpa [hj] using this
  have h1 := R.root j hw (by rw [hj]; exact P490.ct_zero _ _)
  rw [show tutteNext S.map (δ j (!(runWord s runs)[j])) = P2128.bs S.map t from R.loop.base h] at h1
  have h2 : bs S.map (opp S t) = A := by
    rw [opp_bs]
    have : tutteFlip S.map (bs S.map t) = tutteFlip S.map (tutteFlip S.map A) := congrArg _ h1
    rw [this]; exact P70.tutteFlip_involutive _ _
  change sideNumber (bs S.map (opp S t)) = _
  rw [h2]; exact R.act

/-- **A base which a ring uses up** is the one at its first letter, and the other side of it is the active slot, which stands in the inputs. -/
theorem root_out (hF : S.Fit) (H : Num S k i r) (hr : isRing r = true) {n b t} (ht : S.flag (k,n,b) = some t) (hu : bs S.map t ∈ Cs S i r) :
    n = 0 ∧ (∃ y, (label S (opp S t),0) ∈ port S k false y) ∧ ∀ z, mosaicState S.real.sample r.address (pc S i r).first = some z → label S (opp S t) = z.frame.active := by
  obtain ⟨z, e, s, runs, δ, A, J, a1, a2, G, a4, R, hJ, hf, hroot, hin⟩ := ring_read' hF H hr
  obtain ⟨j, h1, h2⟩ := (hf _ _ _).1 ht
  obtain ⟨e', g1, g2, g3⟩ := (ring_cons hr).1 hu
  cases a2.symm.trans g1
  obtain ⟨-, g4⟩ := (at_iff a2).1 g2
  have hb : tutteNext S.map (δ j (!(runWord s runs)[j])) = bs S.map t := R.loop.base h2
  have hj : j.val = 0 := by
    by_contra h0
    cases hw : (runWord s runs)[j] with
    | false =>
      obtain ⟨a, -, h3⟩ := R.inner j hw
      exact g3 ⟨a, h3.symm.trans hb⟩
    | true =>
      have h3 : P490.ct (runWord s runs) true j.val ≠ 0 := by
        obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero h0
        have := P2128.word_pos (s := s) (runs := runs) ⟨m, by have := j.isLt; omega⟩
        rw [← P1646.count_ct, hm]
        unfold P2128.cnt at this; rw [P2128.ofFn_word] at this; exact this.ne'
      have h4 := List.mem_of_getElem? (R.outer j hw h3)
      rw [hb] at h4
      obtain ⟨d, -, h5⟩ := P1312.mem_boundary.1 h4
      exact g4 ⟨d, P656.sideNumber_injective h5⟩
  have hact := root_letter R hj h2
  have hold := (hroot j hj).1 (List.mem_of_getElem? h1)
  refine ⟨?_, ⟨0, ?_⟩, fun z' hz' => by cases a1.symm.trans hz'; exact hact⟩
  · by_contra h0
    obtain ⟨hn, h3⟩ := List.getElem?_eq_some_iff.1 h1
    have h4 : J[0] < J[n] := List.pairwise_iff_getElem.1 hJ 0 n (by omega) hn (Nat.pos_of_ne_zero h0)
    rw [h3] at h4
    have : J[0].val < j.val := h4
    omega
  · rw [H.ports, ite_eq_right (by simp), hin, ite_eq_left hold, fresh_iff, hact]
    exact ⟨.inl rfl, P1649.mem_sideLabels.2 (.inl ⟨rfl, rfl⟩), P1802.active_out a1 a2⟩

/-- What stands in the inputs of a ring is the other side of the base at its first letter. -/
theorem root_in (hF : S.Fit) (H : Num S k i r) (hr : isRing r = true) {y v q} (hv : (v,q) ∈ port S k false y) : q = 0 ∧ ∀ b t, S.flag (k,0,b) = some t → label S (opp S t) = v := by
  obtain ⟨z, e, s, runs, δ, A, J, a1, a2, G, a4, R, hJ, hf, hroot, hin⟩ := ring_read' hF H hr
  rw [H.ports, ite_eq_right (by simp), hin] at hv
  split_ifs at hv with hold
  swap
  · simp at hv
  obtain ⟨b1, b2, b3, b4⟩ := fresh_active G.ev hv
  obtain ⟨p, p1, p2⟩ := P1685.gone G.ev
  have hact : v = z.frame.active := by
    rcases p1 v b1 b2 b3 with h | h
    · exact h
    · exact h.trans (p2 ⟨_, _, a4⟩)
  refine ⟨b4 hact, fun b t ht => ?_⟩
  obtain ⟨j, h1, h2⟩ := (hf _ _ _).1 ht
  have hj : j.val = 0 := by
    have h3 := (hroot ⟨0, j.pos⟩ rfl).2 hold
    obtain ⟨n, hn, h4⟩ := List.getElem_of_mem h3
    obtain ⟨h0, h5⟩ := List.getElem?_eq_some_iff.1 h1
    rcases Nat.eq_zero_or_pos n with rfl | hp
    · rw [h5] at h4; rw [h4]
    · have h6 : J[0] < J[n] := List.pairwise_iff_getElem.1 hJ 0 n h0 hn hp
      rw [h5, h4] at h6
      exact absurd h6 (Nat.not_lt_zero _)
  rw [hact]; exact root_letter R hj h2
end ring

end CriticalFK.P2247
