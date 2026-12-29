import CriticalFK.P1648Source

/-! P1648: the labels created on the outer side of a slice of a designated ring are arcs on the two sides of the caller just after the jump. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1648
open I01 S08 S03 P799 P965 P1645 P872 P865 P1514 P1647
open P873 (IsCentral)

section one
variable {x : PalmSample} {P : ℝ} {h : ℕ} {m : MosaicMarks}

/-- The place on the boundary of the survivor where the slice begins, plus one. -/
def low0 (s : F14.Side) (N lo hi : ℕ) : ℕ := if s = .left then lo else N - hi

/-- The place of the active slot after the step. -/
def act0 (s : F14.Side) (N : ℕ) : ℕ := if s = .left then 0 else N - 2

/-- One sample: the outer labels after the step. -/
theorem outer_one {i : ℕ} {r} (hi : (mosaicRequests h)[i]? = some r) (hr : isRing r = true)
    (hv : (readMosaicPiece x P (mosaicRequests h) m i r).Valid P (mosaicRequests h) m) {c} (hc : mosaicCaller x r.address = some c)
    (h0 : 0 < (mosaicTrace x r.address).length) {z e s runs} (hz : jumpAt x P h m r.address i z e) (hs : e.step = .face s runs) (h2 : 2 ≤ runs.length)
    (hw : e.after.Valid) (hpe : IsPeelEvent x.2.1 z e) :
    let N := runs.length
    let lo := ⌊(N : ℝ) * (cuts m r).1⌋₊
    let hi' := ⌊(N : ℝ) * (cuts m r).2⌋₊
    let B := e.after.disk.boundary
    lo ≤ hi' ∧ hi' ≤ N ∧ B[act0 s N]? = some e.after.frame.active ∧ act0 s N ≤ (e.after.frame.sideList .right).length ∧
      (∀ k d, Rel B (chartInterface x P h m (i, true, 0)) k d ↔
        max (low0 s N lo hi' : ℤ) 1 - 1 ≤ k ∧ k < (low0 s N lo hi' : ℤ) + (hi' - lo : ℕ) - 1 ∧ d = 1 - (low0 s N lo hi' : ℤ) + 1 * k) ∧
      ∀ v ∈ Lb (chartInterface x P h m (i, true, 0)), v ∈ B ∧ v ∉ z.disk.boundary := by
  intro N lo hi' B
  obtain ⟨z', e', s', runs', k1, -, k3, k4, k5, ⟨ρ, k6, k7⟩, -⟩ := face_read hi hr hv
  cases hz.1.symm.trans k1.1; cases hz.2.symm.trans k1.2; cases hs.symm.trans k3
  have k4 : lo < hi' := k4
  have k5 : hi' ≤ N := k5
  obtain ⟨-, f1, f2, -⟩ := face_eats hc h0 hz.1 hz.2 hs h2
  have hB : B.Nodup := P656.boundary_nodup _ hw.1
  have hL : B.length = e.after.frame.left.length + e.after.frame.right.length + 2 := by
    obtain ⟨-, -, i, hr⟩ := hw
    have := congrArg List.length hr
    simp only [SlotFrame.slots, List.length_reverse, List.length_cons, List.length_append, List.length_rotate, List.length_nil] at this
    change _ = B.length at this
    omega
  have hN : N ≤ B.length ∧ act0 s N ≤ (e.after.frame.sideList .right).length := by
    unfold act0
    cases s with
    | left => simp only [SlotFrame.sideList] at f1 ⊢; exact ⟨by omega, by simp⟩
    | right => simp only [SlotFrame.sideList] at f1 ⊢; exact ⟨by omega, by simp only [reduceCtorEq, if_false]; omega⟩
  have hlt : act0 s N < B.length := by simp only [SlotFrame.sideList] at hN; omega
  have e1 : (if s = .left then List.range' lo (hi' - lo) else List.range' (runs.length - hi') (hi' - lo)) = List.range' (low0 s N lo hi') (hi' - lo) := by
    unfold low0; split_ifs <;> rfl
  have k7 : chartInterface x P h m (i, true, 0) = (((List.range' (low0 s N lo hi') (hi' - lo)).map
      fun r => if r = 0 then ρ else B[r - 1]?.getD 0).zipIdx).filter fun q => q.1 ∈ B := by rw [← e1]; exact k7
  have hle : low0 s N lo hi' + (hi' - lo) ≤ N := by unfold low0; split_ifs <;> omega
  refine ⟨k4.le, k5, ?_, hN.2, fun k d => outer_rel hB k6 (by omega) k7 k d, fun v hv => ?_⟩
  · have := (P1646.Gap5_of.2 _ _ _ z e s runs hz.1 hz.2 hs).2.2 h2
    have h3 : e.after.frame.active = B[act0 s N]?.getD 0 := this
    rw [h3, List.getElem?_eq_getElem hlt]; rfl
  · obtain ⟨⟨v, d⟩, h3, rfl⟩ := List.mem_map.1 hv
    rw [k7, List.mem_filter, List.mem_zipIdx_iff_getElem?, get_range] at h3
    obtain ⟨⟨h4, h5⟩, h6⟩ := h3
    have h6 : v ∈ B := by simpa using h6
    refine ⟨h6, ?_⟩
    split_ifs at h5 with h7
    · exact (k6 (h5 ▸ h6)).elim
    · have h8 : low0 s N lo hi' + d - 1 < B.length := by omega
      rw [List.getElem?_eq_getElem h8, Option.getD_some] at h5
      obtain ⟨z1, hz1, -, hx, -⟩ := step_data hc hz.2
      cases hz.1.symm.trans hz1
      exact (P1646.new_slots hx hpe.1.1 hw.1 (P1172.event_face hpe hs) (P874.valid_pos hpe.1)
        (m := low0 s N lo hi' + d - 1) (v := v) ((List.getElem?_eq_getElem h8).trans (congrArg some h5))).2 (by omega)
end one

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {m : MosaicMarks} {n n' : S12.Address} {h : ℕ}

section ring
variable (E : Env p ω h m) {i : ℕ} {r : MosaicRequest} (hi : (mosaicRequests h)[i]? = some r) (hr : isRing r = true)
include E hi hr

/-- The outer labels are on the boundary after the jump and not before it. -/
theorem outer_mem : ∀ᶠ j in atTop, ∃ c z w, mosaicCaller (p.finite j ω) r.address = some c ∧
    mosaicState (p.finite j ω) r.address (stp p ω h m r.address (.beforeJump i) j) = some z ∧
    mosaicState (p.finite j ω) r.address (stp p ω h m r.address (.afterJump i) j) = some w ∧
    stp p ω h m r.address (.afterJump i) j = stp p ω h m r.address (.beforeJump i) j + 1 ∧
    ∀ v ∈ Lb (chartInterface (p.finite j ω) (p.scale j) h m (i, true, 0)), v ∈ w.disk.boundary ∧ v ∉ z.disk.boundary := by
  filter_upwards [ring_state E hi hr, E.set.legal.at hi] with j ⟨c, z, e, s, runs, h1, h2, h3, h4, h5, h6, h7, h8⟩ hv
  exact ⟨c, z, e.after, h1, h3.1, h5, h6, (outer_one hi hr hv h1 h2 h3 h7 (by omega) (valid_state h1 h2 h5) h4).2.2.2.2.2⟩

/-- **The outer side of a slice** is anchored just after the jump. -/
theorem outer_anch : Anch p ω h m (fun j => chartInterface (p.finite j ω) (p.scale j) h m (i, true, 0)) r.address (.afterJump i) := by
  have hj := (ring_jump hr).1
  have C := cls E.set r.address
  obtain ⟨s, hs⟩ := ring_side E hi hr
  obtain ⟨c1, c2, hcut⟩ := ring_times (m := m) hi hr
  have ca : IsCut h r.address (.afterJump i) := .after hi rfl hj
  have G : ∀ᶠ j in atTop, ∃ N : ℕ, ∃ c z e runs, mosaicCaller (p.finite j ω) r.address = some c ∧ 0 < (mosaicTrace (p.finite j ω) r.address).length ∧
      jumpAt (p.finite j ω) (p.scale j) h m r.address i z e ∧ mosaicState (p.finite j ω) r.address (stp p ω h m r.address (.afterJump i) j) = some e.after ∧
      e.step = .face s runs ∧ runs.length = N ∧ e.after.Valid ∧
      (e.after.frame.sideList s).length + 2 = (z.frame.sideList s).length + N ∧ 2 ≤ N ∧
      ⌊(N : ℝ) * mosaicTime m (ringTimes r).1⌋₊ ≤ ⌊(N : ℝ) * mosaicTime m (ringTimes r).2⌋₊ ∧ ⌊(N : ℝ) * mosaicTime m (ringTimes r).2⌋₊ ≤ N ∧
      e.after.disk.boundary[act0 s N]? = some e.after.frame.active ∧ act0 s N ≤ (e.after.frame.sideList .right).length ∧
      (∀ k d, Rel e.after.disk.boundary (chartInterface (p.finite j ω) (p.scale j) h m (i, true, 0)) k d ↔
        max (low0 s N ⌊(N : ℝ) * mosaicTime m (ringTimes r).1⌋₊ ⌊(N : ℝ) * mosaicTime m (ringTimes r).2⌋₊ : ℤ) 1 - 1 ≤ k ∧
        k < (low0 s N ⌊(N : ℝ) * mosaicTime m (ringTimes r).1⌋₊ ⌊(N : ℝ) * mosaicTime m (ringTimes r).2⌋₊ : ℤ) +
          (⌊(N : ℝ) * mosaicTime m (ringTimes r).2⌋₊ - ⌊(N : ℝ) * mosaicTime m (ringTimes r).1⌋₊ : ℕ) - 1 ∧
        d = 1 - (low0 s N ⌊(N : ℝ) * mosaicTime m (ringTimes r).1⌋₊ ⌊(N : ℝ) * mosaicTime m (ringTimes r).2⌋₊ : ℤ) + 1 * k) ∧
      ∀ v ∈ Lb (chartInterface (p.finite j ω) (p.scale j) h m (i, true, 0)), v ∈ e.after.disk.boundary := by
    filter_upwards [ring_state E hi hr, E.set.legal.at hi, hs] with j ⟨c, z, e, s', runs, h1, h2, h3, h4, h5, h6, h7, h8⟩ hv h9
    obtain ⟨runs', h10⟩ := h9 z e h3
    cases h7.symm.trans h10
    have hw := valid_state h1 h2 h5
    obtain ⟨-, f1, -⟩ := face_eats h1 h2 h3.1 h3.2 h7 (by omega)
    obtain ⟨k1, k2, k3, k4, k5, k6⟩ := outer_one hi hr hv h1 h2 h3 h7 (by omega) hw h4
    rw [hcut] at k1 k2 k5
    exact ⟨runs.length, c, z, e, runs, h1, h2, h3, h5, h7, rfl, hw, f1, by omega, k1, k2, k3, k4, k5, fun v hv => (k6 v hv).1⟩
  obtain ⟨N, G⟩ := G.choice
  have hNj : ∀ᶠ j in atTop, ∃ z e runs, jumpAt (p.finite j ω) (p.scale j) h m r.address i z e ∧ e.step = .face s runs ∧ N j = runs.length := by
    filter_upwards [G] with j ⟨c, z, e, runs, _, _, h3, _, h5, h6, _⟩; exact ⟨z, e, runs, h3, h5, h6.symm⟩
  have Lbef := seen_len (p := p) (ω := ω) (m := m) (.before hi rfl hj) s
  have Laft := fun s' => seen_len (p := p) (ω := ω) (m := m) ca s'
  have kN : KK p ω h m r.address fun j => (N j : ℤ) := by
    refine C.congr (C.addc (C.sub (Laft s) Lbef) 2) ?_
    filter_upwards [G] with j ⟨c, z, e, runs, _, _, h3, h4, _, _, _, h8, _⟩
    rw [sideLen_eq h4, sideLen_eq h3.1]; omega
  have kt : ∀ t, RingCut h i r.address t → KK p ω h m r.address fun j => (⌊(N j : ℝ) * mosaicTime m t⌋₊ : ℤ) := fun t ht =>
    C.congr (C.sub (C.add Lbef kN) (seen_slice E.set ht hNj)) (.of_forall fun j => by simp only [lowAt]; rw [low_self]; ring)
  have k1 := kt _ c1
  have k2 := kt _ c2
  have kl : KK p ω h m r.address fun j => (low0 s (N j) ⌊(N j : ℝ) * mosaicTime m (ringTimes r).1⌋₊ ⌊(N j : ℝ) * mosaicTime m (ringTimes r).2⌋₊ : ℤ) := by
    unfold low0
    by_cases h0 : s = .left
    · simpa only [h0, if_true] using k1
    · simp only [h0, if_false]
      refine C.congr (C.sub kN k2) ?_
      filter_upwards [G] with j ⟨c, z, e, runs, _, _, _, _, _, _, _, _, _, _, h11, _⟩
      omega
  have kd : KK p ω h m r.address fun j => ((⌊(N j : ℝ) * mosaicTime m (ringTimes r).2⌋₊ - ⌊(N j : ℝ) * mosaicTime m (ringTimes r).1⌋₊ : ℕ) : ℤ) := by
    refine C.congr (C.sub k2 k1) ?_
    filter_upwards [G] with j ⟨c, z, e, runs, _, _, _, _, _, _, _, _, _, h10, _⟩
    omega
  have ka : KK p ω h m r.address fun j => (act0 s (N j) : ℤ) := by
    unfold act0
    by_cases h0 : s = .left
    · exact C.congr (C.const 0) (.of_forall fun j => by simp [h0])
    · simp only [h0, if_false]
      refine C.congr (C.sub kN (C.const 2)) ?_
      filter_upwards [G] with j ⟨c, z, e, runs, _, _, _, _, _, _, _, _, h9, _⟩
      omega
  have kL : KK p ω h m r.address fun j => (sideLen (p.finite j ω) r.address (stp p ω h m r.address (.afterJump i) j) .left +
      sideLen (p.finite j ω) r.address (stp p ω h m r.address (.afterJump i) j) .right + 2 : ℤ) := C.addc (C.add (Laft .left) (Laft .right)) 2
  have a := Arcs3.one (K := KK p ω h m r.address) (τ := 1) (C.sub (C.max kl (C.const 1)) (C.const 1)) (C.sub (C.add kl kd) (C.const 1)) (C.sub (C.const 1) kl)
    (.of_forall fun _ _ _ => Iff.rfl)
  have len : ∀ {j} {w : PeelState (ST1.representative (p.finite j ω).2.1.1.1)},
      mosaicState (p.finite j ω) r.address (stp p ω h m r.address (.afterJump i) j) = some w → w.Valid →
      ((w.disk.boundary.length : ℕ) : ℤ) = sideLen (p.finite j ω) r.address (stp p ω h m r.address (.afterJump i) j) .left +
      sideLen (p.finite j ω) r.address (stp p ω h m r.address (.afterJump i) j) .right + 2 := fun {j w} h1 h2 => by
    rw [sideLen_eq h1, sideLen_eq h1]
    obtain ⟨-, -, i, hr⟩ := h2
    have := congrArg List.length hr
    simp only [SlotFrame.slots, SlotFrame.sideList, List.length_reverse, List.length_cons, List.length_append, List.length_rotate, List.length_nil] at this ⊢
    omega
  refine ⟨ca, ?_, ?_, fun s' => ?_, fun σ y hσ hy => ?_, fun σ y hσ hy => ?_⟩
  · filter_upwards [G] with j ⟨c, z, e, runs, h1, h2, _, h4, _⟩; exact ⟨c, _, h1, h2, h4⟩
  · filter_upwards [G] with j ⟨c, z, e, runs, _, _, _, h4, _, _, h7, _, _, _, _, _, _, _, h15⟩
    exact ⟨_, h4, oldBoundary_of_subset h7.1 h15⟩
  · have hρ : sg s' = 1 ∨ sg s' = -1 := by cases s' <;> simp [sg]
    have hu : KK p ω h m r.address fun j => (act0 s (N j) : ℤ) - sg s' * sideLen (p.finite j ω) r.address (stp p ω h m r.address (.afterJump i) j) s' :=
      C.sub ka (C.sgn (Laft s') hρ)
    refine ⟨1 * sg s', by simpa using hρ, ((((a.move C hρ (.inl rfl) hu).or ((a.move C hρ (.inl rfl) (C.add hu kL)).or
      (a.move C hρ (.inl rfl) (C.sub hu kL)))).ge C (C.const 0)).lt C (Laft s')).congr ?_⟩
    filter_upwards [G] with j ⟨c, z, e, runs, _, _, _, h4, _, _, h7, _, _, _, _, h12, h13, h14, h15⟩ k d
    rw [AtS.iff h4, slot_rel h7 h12, h14, h14, h14, len h4 h7, sideLen_eq h4]
  · refine (a.point C hσ (.inl rfl) ka hy).congr ?_
    filter_upwards [G] with j ⟨c, z, e, runs, _, _, _, h4, _, _, h7, _, _, _, _, h12, h13, h14, h15⟩ d b
    rw [AtS.iff h4, ← rel_at h12, h14]
  · refine (a.point C hσ (.inl rfl) (C.addc (C.add ka (Laft .left)) 1) hy).congr ?_
    filter_upwards [G] with j ⟨c, z, e, runs, _, _, _, h4, _, _, h7, _, _, _, _, h12, h13, h14, h15⟩ d b
    obtain ⟨hL, -, q, h16, h17⟩ := slot_place h7 h12
    have h18 : ((act0 s (N j) : ℤ) + sideLen (p.finite j ω) r.address (stp p ω h m r.address (.afterJump i) j) .left + 1) = q := by
      rw [sideLen_eq h4]
      simp only [SlotFrame.sideList] at h13 ⊢
      rcases h17 with h | h
      · exact h.symm
      · omega
    rw [AtS.iff h4, ← rel_at h16, h14, h18]
end ring

end CriticalFK.P1648
