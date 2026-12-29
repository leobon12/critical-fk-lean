import CriticalFK.P2017Nice
import CriticalFK.P1989

/-! P2017: the slices of the rings are `Nice`. The proofs are those of `P1989Slice` and `P1989Rings` with `Nice` in place of `P1989.Good`; at the end
the numbers of the interfaces: they count the slots of the list from 0 or 1 (`ring_zip`, `central_zip`). -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P2017
open I01 S08 P965 P873 P872 P865 P1514 P1989
open P1649 hiding lab
open P1893 (Seen LooseSharp Loose)
open P1302 (callers readsTarget)
open P1981 (Env)

variable {c : FiniteChartCode} {Q : ℕ → ℝ} {M : ℕ → MosaicMarks} {X : ℕ → PalmSample} {n : S12.Address}

/-- **The outer sides of the slices.** -/
theorem outer (E : Env c Q M X) {i : ℕ} {r : MosaicRequest} (hi : (mosaicRequests c.key.requests)[i]? = some r) (hr : isRing r = true) :
    Nice c Q M X (lab c Q M X i true 0) := by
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
    refine Nice.side C hr' ca .left (A := fun j => ((max (q j).2.1 1 - 1 : ℕ) : ℤ)) (B := fun j => (((q j).2.2 - 1 : ℕ) : ℤ))
      (seen_of (seen_add (seen_max C hn k1 (.const _ 1)) (-1)) ?_) (seen_of (seen_add k2 (-1)) ?_) ?_
    · exact .of_forall fun j => by omega
    · filter_upwards [G] with j ⟨_, _, _, _, _, _, _, _, h1, h2, h3, _⟩; omega
    · filter_upwards [G] with j ⟨_, e, _, _, _, _, _, _, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
      rw [h9, ite_eq_left rfl, show (q j).2.1 + ((q j).2.2 - (q j).2.1) - 1 = (q j).2.2 - 1 by omega]
      exact left_reads h4 h5 h7 (by omega)
  · obtain rfl : s = .right := side_right h0
    have K : Nice c Q M X fun j => (lab c Q M X i true 0 j).reverse := by
      refine Nice.side C hr' ca .right (A := fun j => ((q j).2.1 : ℤ)) (B := fun j => Min.min ((q j).2.2 : ℤ) ((q j).1 - 1))
        k1 (seen_min C hn k2 (kN.sub (.const _ 1))) ?_
      · filter_upwards [G] with j ⟨_, e, _, _, _, _, _, _, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
        rw [h9, ite_eq_right (by simp)]
        simp only [P1648.act0, reduceCtorEq, ite_false] at h7 h8
        have := right_reads h4 h5 h7 h8 (a := max ((q j).1 - (q j).2.2) 1 - 1) (b := (q j).1 - (q j).2.2 + ((q j).2.2 - (q j).2.1) - 1) (by omega) (by omega)
        convert this using 1 <;> omega
    exact K.reverse.congr (.of_forall fun j => (List.reverse_reverse _).symm)

/-- **Slices of the central ring.** -/
theorem central (E : Env c Q M X) {i : ℕ} {a b : MosaicTime} (hi : (mosaicRequests c.key.requests)[i]? = some (.central a b)) (k : ℕ) :
    Nice c Q M X (lab c Q M X i true k) := by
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
  · refine Nice.arc n0 (A := fun j => ⌊(palmBlue (X j) : ℝ) * mosaicTime (M j) a⌋₊) (B := fun j => ⌊(palmBlue (X j) : ℝ) * mosaicTime (M j) b⌋₊)
      (.blue hm (.inl rfl)) (.blue hm (.inr rfl)) ?_ ?_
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
    have G : Nice c Q M X fun j => (lab c Q M X i true 1 j).reverse := by
      refine Nice.arc n1 (A := fun j => (palmRed (X j) : ℤ) - innerBefore (centralPanel (X j)) ⌊(palmBlue (X j) : ℝ) * mosaicTime (M j) b⌋₊ + 1)
        (B := fun j => (palmRed (X j) : ℤ) - innerBefore (centralPanel (X j)) ⌊(palmBlue (X j) : ℝ) * mosaicTime (M j) a⌋₊ + 1)
        (cut b (.inr rfl)) (cut a (.inl rfl)) ?_ ?_
      · filter_upwards [in1, hP] with j h1 h3; omega
      · filter_upwards [e, legal_at E hi, hP, in1] with j ⟨pair, d, d', hp, _, _, h1, h2⟩ hv h3 h4
        obtain ⟨k1, k2, -, k3, -⟩ := P1648.central_read hi hv hp
        have := arc_backward h1 (R := palmRed (X j)) (by have h5 := rim_length h1; rw [h3.2.1] at h5; exact_mod_cast h5) h4.2 h4.1
        rw [lab, k3, List.zipIdx_map_fst, ← h2]; exact this
    exact G.reverse.congr (.of_forall fun j => (List.reverse_reverse _).symm)
  · exact Nice.nil.congr (cr.mono fun j ⟨_, _, h⟩ => by rw [lab, h]; rfl)

/-- **The inner sides of the other slices.** -/
theorem inner (E : Env c Q M X) {i : ℕ} {r : MosaicRequest} (hi : (mosaicRequests c.key.requests)[i]? = some r) (hr : isRing r = true) :
    Nice c Q M X (lab c Q M X i true 1) := by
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
  have K : Nice c Q M X fun j => (lab c Q M X i true 1 j).reverse := by
    by_cases h0 : s = .left
    · refine Nice.arc hn' (seen_add (kN.sub m4) 1) (seen_add (kN.sub m3) 1) ?_ ?_
      · filter_upwards [hR, hq] with j a b; omega
      · filter_upwards [G] with j ⟨_, _, _, c, _, _, _, _, _, b1, b2, b3, _, b4, b5⟩
        rw [b5, ite_eq_left h0, ite_eq_left h0]
        exact arc_backward b3 b4 b2 b1
    · refine Nice.arc hn' (seen_add m3 1) (seen_add m4 1) ?_ ?_
      · filter_upwards [hR, hq] with j a b; omega
      · filter_upwards [G] with j ⟨_, _, _, c, _, _, _, _, _, b1, b2, b3, _, b4, b5⟩
        rw [b5, ite_eq_right h0, ite_eq_right h0]
        have := arc_backward b3 b4 (lo := (q j).1 - (q j).2.2) (hi := (q j).1 - (q j).2.1) (Nat.sub_le _ _) (by omega)
        convert this using 1 <;> omega
  exact K.reverse.congr (.of_forall fun j => (List.reverse_reverse _).symm)

/-- Only the first entry may be dropped. -/
theorem head_zip {f : ℕ → ℕ} {S : List ℕ} {lo k : ℕ} (h0 : f 0 ∉ S) (h1 : ∀ r, 1 ≤ r → r < lo + k → f r ∈ S) :
    ∃ o, ((List.range' lo k).map f).zipIdx.filter (fun q => decide (q.1 ∈ S)) =
      ((((List.range' lo k).map f).zipIdx.filter fun q => decide (q.1 ∈ S)).map Prod.fst).zipIdx o := by
  have all : ∀ lo' k' o, 1 ≤ lo' → lo' + k' ≤ lo + k → ((List.range' lo' k').map f |>.zipIdx o).filter (fun q => decide (q.1 ∈ S)) = ((List.range' lo' k').map f).zipIdx o := by
    intro lo' k' o h2 h3
    refine List.filter_eq_self.2 fun q hq => ?_
    have := List.mem_of_getElem? (List.mk_mem_zipIdx_iff_le_and_getElem?_sub.1 (show (q.1, q.2) ∈ _ from hq)).2
    obtain ⟨r, hr, e⟩ := List.mem_map.1 this
    rw [List.mem_range'_1] at hr
    simpa [← e] using h1 r (by omega) (by omega)
  rcases Nat.eq_zero_or_pos lo with rfl | hlo
  · rcases k with - | k
    · exact ⟨0, by simp⟩
    · refine ⟨1, ?_⟩
      have e : ((List.range' 0 (k + 1)).map f).zipIdx.filter (fun q => decide (q.1 ∈ S)) = ((List.range' 1 k).map f).zipIdx 1 := by
        rw [List.range'_succ, List.map_cons, List.zipIdx_cons, List.filter_cons, ite_eq_right (by simpa using h0)]
        exact all 1 k 1 le_rfl (by omega)
      rw [e, List.zipIdx_map_fst]
  · exact ⟨0, by rw [all lo k 0 hlo le_rfl, List.zipIdx_map_fst]⟩

/-- **The numbers of a slice.** -/
theorem ring_zip (E : Env c Q M X) {i : ℕ} {r : MosaicRequest} (hi : (mosaicRequests c.key.requests)[i]? = some r) (hr : isRing r = true) (k : ℕ) :
    ∀ᶠ j in atTop, ∃ o, chartInterface (X j) (Q j) c.key.requests (M j) (i, true, k) = (lab c Q M X i true k j).zipIdx o := by
  filter_upwards [ring_state E hi hr, legal_at E hi] with j ⟨d, z, e, s', runs, h1, h2, h3, h4, h5, h6, h7, h8⟩ hv
  obtain ⟨-, f1, -⟩ := P1647.face_eats h1 h2 h3.1 h3.2 h7 (by omega)
  obtain ⟨z', e', s, runs', k1, k2, k5, k6, k7, ⟨ρ, hρ, k8⟩, k9, k10⟩ := P1648.face_read hi hr hv
  cases h3.1.symm.trans k1.1; cases h3.2.symm.trans k1.2
  cases h7.symm.trans k5
  have hw := P1647.valid_state h1 h2 h5
  rcases k with - | - | k
  · rw [lab, k8]
    have hL := (P1647.sideLen_eq h5)
    have hB : runs.length ≤ e.after.disk.boundary.length + 1 := by
      have k3 := (P1648.outer_one hi hr hv h1 h2 h3 h7 (by omega) hw h4).2.2.1
      have hL : e.after.frame.left.length + e.after.frame.right.length + 2 = e.after.disk.boundary.length := (P1648.slot_place hw k3).1.symm
      cases s' <;> simp only [SlotFrame.sideList, reduceCtorEq, ite_true, ite_false] at f1 <;> omega
    have key : ∀ lo hi : ℕ, hi ≤ runs.length → lo < hi → ∀ r, 1 ≤ r → r < lo + (hi - lo) →
        (if r = 0 then ρ else e.after.disk.boundary[r - 1]?.getD 0) ∈ e.after.disk.boundary := fun lo hi a b r a1 a2 => by
      rw [ite_eq_right (by omega), List.getElem?_eq_getElem (by omega)]; exact List.getElem_mem _
    by_cases h0 : s' = .left
    · rw [ite_eq_left h0]
      exact head_zip (f := fun r => if r = 0 then ρ else e.after.disk.boundary[r - 1]?.getD 0) (by simpa using hρ) (key _ _ k7 k6)
    · rw [ite_eq_right h0]
      refine head_zip (f := fun r => if r = 0 then ρ else e.after.disk.boundary[r - 1]?.getD 0) (by simpa using hρ) fun r a1 a2 => ?_
      exact key 0 runs.length le_rfl (by omega) r a1 (by omega)
  · exact ⟨0, by rw [lab, k9, List.zipIdx_map_fst]⟩
  · exact ⟨0, by rw [lab, k10]; rfl⟩

theorem central_zip (E : Env c Q M X) {i : ℕ} {a b : MosaicTime} (hi : (mosaicRequests c.key.requests)[i]? = some (.central a b)) (k : ℕ) :
    ∀ᶠ j in atTop, ∃ o, chartInterface (X j) (Q j) c.key.requests (M j) (i, true, k) = (lab c Q M X i true k j).zipIdx o := by
  filter_upwards [P1981.central_ev E, legal_at E hi] with j ⟨pair, d, d', hp, _⟩ hv
  obtain ⟨k1, k2, k3, k4, k5⟩ := P1648.central_read hi hv hp
  rcases k with - | - | k
  · exact ⟨0, by rw [lab, k3, List.zipIdx_map_fst]⟩
  · exact ⟨0, by rw [lab, k4, List.zipIdx_map_fst]⟩
  · exact ⟨0, by rw [lab, k5]; rfl⟩

end CriticalFK.P2017
