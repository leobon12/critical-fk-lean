import CriticalFK.P1989Jump
import CriticalFK.P1649Rings
import CriticalFK.P1981Source

/-! P1989: the two sides of the central slices and the inner sides of the other slices. The text of `P1649Rings` with changing marks. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1989
open I01 S08 P965 P873 P872 P865 P1514 P1649
open P1893 (Seen LooseSharp Loose)
open P1302 (callers readsTarget)
open P1981 (Env)

variable {c : FiniteChartCode} {Q : ℕ → ℝ} {M : ℕ → MosaicMarks} {X : ℕ → PalmSample} {n : S12.Address}

/-- **Every designated jump cuts off a caller of the chart.** -/
theorem kid_at (E : Env c Q M X) {i : ℕ} {r : MosaicRequest} (hi : (mosaicRequests c.key.requests)[i]? = some r) (hj : r.isJump = true) :
    ∃ s, child r.address s ∈ callers c ∧ ∀ j, P1981.Kid c (Q j) (M j) (X j) r.address s i r := by
  have G := P1986.st' (E.draft 0)
  obtain ⟨b, hb, ⟨h1, h2, h3⟩, h4⟩ := P1596.mem_entered.1 (G.jump_entered ⟨i, r, hi, hj, rfl, rfl⟩)
  rcases P1649.child_cases b with h | h | ⟨a, s, rfl⟩
  · exact absurd h h1
  · exact absurd h h2
  rw [P1596.child_drop] at h3
  subst h3
  have B : P1986.By c (Q 0) (M 0) (X 0) (child r.address s) i r := by
    refine ⟨hi, hj, (P1596.child_drop _ _).symm, ?_⟩
    rw [h4, P1596.child_drop]; exact (P1921.piece_desig G hi hj).symm
  exact ⟨s, hb, fun j => P1981.kid_by (E.draft j) hb ⟨hi, hj, B.addr,
    ((E.firm.alike 0 j).child _ hb h1 h2 i (List.getElem?_eq_some_iff.1 hi).1).2 B.step⟩⟩

/-- **Slices of the central ring.** -/
theorem central (E : Env c Q M X) {i : ℕ} {a b : MosaicTime} (hi : (mosaicRequests c.key.requests)[i]? = some (.central a b)) (k : ℕ) :
    Good c Q M X (lab c Q M X i true k) := by
  have C := ctx_of E
  have hm := List.mem_of_getElem? hi
  have n0 : [] ∈ callers c := P1983.nil_mem (E.draft 0)
  have n1 : [0] ∈ callers c := P1981.red_mem E
  have hP := P1981.palm_blue E
  have e := P1981.central_ev E
  have cr : ∀ᶠ j in atTop, ⌊(palmBlue (X j) : ℝ) * mosaicTime (M j) a⌋₊ < ⌊(palmBlue (X j) : ℝ) * mosaicTime (M j) b⌋₊ ∧
      ⌊(palmBlue (X j) : ℝ) * mosaicTime (M j) b⌋₊ ≤ palmBlue (X j) ∧ ∀ k, chartInterface (X j) (Q j) c.key.requests (M j) (i, true, k + 2) = [] := by
    filter_upwards [e, legal_at E hi] with j ⟨pair, d, d', hp, _⟩ hv
    obtain ⟨k1, k2, -, -, k3⟩ := P1648.central_read hi hv hp
    exact ⟨k1, k2, k3⟩
  rcases k with - | - | k
  · refine Good.arc C n0 (A := fun j => ⌊(palmBlue (X j) : ℝ) * mosaicTime (M j) a⌋₊) (B := fun j => ⌊(palmBlue (X j) : ℝ) * mosaicTime (M j) b⌋₊)
      (.inl (.blue hm (.inl rfl))) (.inl (.blue hm (.inr rfl))) ?_ ?_
    · filter_upwards [cr, hP] with j ⟨h1, h2, _⟩ h3; omega
    · filter_upwards [e, legal_at E hi, hP] with j ⟨pair, d, d', hp, h1, h2, _⟩ hv h3
      obtain ⟨k1, k2, k3, -⟩ := P1648.central_read hi hv hp
      have := arc_forward h1 (lo := ⌊(palmBlue (X j) : ℝ) * mosaicTime (M j) a⌋₊) (hi := ⌊(palmBlue (X j) : ℝ) * mosaicTime (M j) b⌋₊)
        (by have h4 := rim_length h1; rw [h3.1] at h4; omega) k1.le
      rw [lab, k3, List.zipIdx_map_fst, ← h2]; exact this
  · have cut : ∀ t, t = a ∨ t = b → Seen c Q M X [0] fun j =>
        (palmRed (X j) : ℤ) - innerBefore (centralPanel (X j)) ⌊(palmBlue (X j) : ℝ) * mosaicTime (M j) t⌋₊ + 1 := fun t ht =>
      seen_of (seen_add ((Seen.rim [0]).sub (.red hm ht)) 1) (hP.mono fun j hj => by rw [hj.2.1])
    have in1 : ∀ᶠ j in atTop, innerBefore (centralPanel (X j)) ⌊(palmBlue (X j) : ℝ) * mosaicTime (M j) a⌋₊ ≤
        innerBefore (centralPanel (X j)) ⌊(palmBlue (X j) : ℝ) * mosaicTime (M j) b⌋₊ ∧
        innerBefore (centralPanel (X j)) ⌊(palmBlue (X j) : ℝ) * mosaicTime (M j) b⌋₊ ≤ palmRed (X j) := by
      filter_upwards [cr, hP] with j ⟨h1, h2, _⟩ h3
      exact ⟨P1648.inner_mono _ h1.le, (P1648.inner_mono _ h2).trans h3.2.2.le⟩
    have G : Good c Q M X fun j => (lab c Q M X i true 1 j).reverse := by
      refine Good.arc C n1 (A := fun j => (palmRed (X j) : ℤ) - innerBefore (centralPanel (X j)) ⌊(palmBlue (X j) : ℝ) * mosaicTime (M j) b⌋₊ + 1)
        (B := fun j => (palmRed (X j) : ℤ) - innerBefore (centralPanel (X j)) ⌊(palmBlue (X j) : ℝ) * mosaicTime (M j) a⌋₊ + 1)
        (.inl (cut b (.inr rfl))) (.inl (cut a (.inl rfl))) ?_ ?_
      · filter_upwards [in1, hP] with j h1 h3; omega
      · filter_upwards [e, legal_at E hi, hP, in1] with j ⟨pair, d, d', hp, _, _, h1, h2⟩ hv h3 h4
        obtain ⟨k1, k2, -, k3, -⟩ := P1648.central_read hi hv hp
        have := arc_backward h1 (R := palmRed (X j)) (by have h5 := rim_length h1; rw [h3.2.1] at h5; exact_mod_cast h5) h4.2 h4.1
        rw [lab, k3, List.zipIdx_map_fst, ← h2]; exact this
    exact G.reverse.congr (.of_forall fun j => (List.reverse_reverse _).symm)
  · exact Good.nil.congr (cr.mono fun j ⟨_, _, h⟩ => by rw [lab, h]; rfl)

/-- **The inner sides of the other slices.** -/
theorem inner (E : Env c Q M X) {i : ℕ} {r : MosaicRequest} (hi : (mosaicRequests c.key.requests)[i]? = some r) (hr : isRing r = true) :
    Good c Q M X (lab c Q M X i true 1) := by
  have hj := (ring_jump hr).1
  have C := ctx_of E
  obtain ⟨s0, hn', K0⟩ := kid_at E hi hj
  set n' := child r.address s0
  obtain ⟨s, hs⟩ := P1981.ring_side E hi rfl hj hr
  obtain ⟨c1, c2, -⟩ := P1648.ring_times (m := M 0) hi hr
  have hcut : ∀ j, cuts (M j) r = _ := fun j => (P1648.ring_times (m := M j) hi hr).2.2
  have G : ∀ᶠ j in atTop, ∃ q : ℕ × ℕ × ℕ, ∃ z e runs d, BornAt (X j) (Q j) c.key.requests (M j) r.address n' i z e ∧ e.step = .face s runs ∧ q.1 = runs.sum ∧
      q.2.1 = innerBefore (facePanel (X j).2.1 z e) ⌊(runs.length : ℝ) * mosaicTime (M j) (P1648.ringTimes r).1⌋₊ ∧
      q.2.2 = innerBefore (facePanel (X j).2.1 z e) ⌊(runs.length : ℝ) * mosaicTime (M j) (P1648.ringTimes r).2⌋₊ ∧
      q.2.1 ≤ q.2.2 ∧ q.2.2 ≤ q.1 ∧ mosaicCaller (X j) n' = some d ∧ d.fresh = true ∧ d.disk.boundary.length = q.1 ∧
      lab c Q M X i true 1 j = P965.arc d.disk.boundary (fun k => (q.1 - k) % q.1)
        (if s = .left then q.2.1 else q.1 - q.2.2) (if s = .left then q.2.2 else q.1 - q.2.1) := by
    filter_upwards [hs, legal_at E hi] with j h2 hv
    obtain ⟨z, e, h1, -⟩ := (K0 j).born
    obtain ⟨runs, h5⟩ := h2 z e h1.1
    obtain ⟨z', e', s', runs', k1, k2, k3, k4, k5, -, k6, -⟩ := P1648.face_read hi hr hv
    cases h1.1.1.symm.trans k1.1; cases h1.1.2.symm.trans k1.2
    cases h5.symm.trans k3
    have h1' := h1
    obtain ⟨-, c0, hc0, hc⟩ := h1
    have hd : (detachedCaller (X j).2.1 c0 e).disk = e.child := P505.detachedCaller_disk _ _ _
    have hsum := ((P1645.step_lengths k1.1 k1.2).2 s runs h5).1
    have hall := (P1646.Gap5_of.2 _ _ _ z e s runs k1.1 k1.2 h5).2.1
    rw [hcut] at k4 k5 k6
    refine ⟨(runs.sum, _, _), z, e, runs, _, h1', h5, rfl, rfl, rfl, P1648.inner_mono _ k4.le, (P1648.inner_mono _ k5).trans hall.le, hc, child_fresh h5, ?_, ?_⟩
    · rw [P656.boundary_length, hd, hsum]
    · rw [lab, k6, List.zipIdx_map_fst, hd]; rfl
  obtain ⟨q, G⟩ := G.choice
  have hR : ∀ᶠ j in atTop, rimLen (X j) n' = (q j).1 := G.mono fun j ⟨_, _, _, c, _, _, _, _, _, _, _, h, _, h', _⟩ => by rw [← rim_length h, h']
  have hq : ∀ᶠ j in atTop, (q j).2.1 ≤ (q j).2.2 ∧ (q j).2.2 ≤ (q j).1 := G.mono fun j ⟨_, _, _, c, _, _, _, _, _, h, h', _⟩ => ⟨h, h'⟩
  have kN : Seen c Q M X n' fun j => ((q j).1 : ℤ) := seen_of (.rim n') (hR.mono fun j h => h.symm)
  have m3 : Seen c Q M X n' fun j => ((q j).2.1 : ℤ) := P1981.seen_inner E kN c1 (N := fun j => (q j).1)
    (G.mono fun j ⟨z, e, runs, d, a1, a2, a3, a4, a5, _⟩ => ⟨z, e, s, runs, a1, a2, a3, a4⟩)
  have m4 : Seen c Q M X n' fun j => ((q j).2.2 : ℤ) := P1981.seen_inner E kN c2 (N := fun j => (q j).1)
    (G.mono fun j ⟨z, e, runs, d, a1, a2, a3, a4, a5, _⟩ => ⟨z, e, s, runs, a1, a2, a3, a5⟩)
  have K : Good c Q M X fun j => (lab c Q M X i true 1 j).reverse := by
    by_cases h0 : s = .left
    · refine Good.arc C hn' (.inl (seen_add (kN.sub m4) 1)) (.inl (seen_add (kN.sub m3) 1)) ?_ ?_
      · filter_upwards [hR, hq] with j a b; omega
      · filter_upwards [G] with j ⟨_, _, _, c, _, _, _, _, _, b1, b2, b3, _, b4, b5⟩
        rw [b5, ite_eq_left h0, ite_eq_left h0]
        exact arc_backward b3 b4 b2 b1
    · refine Good.arc C hn' (.inl (seen_add m3 1)) (.inl (seen_add m4 1)) ?_ ?_
      · filter_upwards [hR, hq] with j a b; omega
      · filter_upwards [G] with j ⟨_, _, _, c, _, _, _, _, _, b1, b2, b3, _, b4, b5⟩
        rw [b5, ite_eq_right h0, ite_eq_right h0]
        have := arc_backward b3 b4 (lo := (q j).1 - (q j).2.2) (hi := (q j).1 - (q j).2.1) (Nat.sub_le _ _) (by omega)
        convert this using 1 <;> omega
  exact K.reverse.congr (.of_forall fun j => (List.reverse_reverse _).symm)

end CriticalFK.P1989
