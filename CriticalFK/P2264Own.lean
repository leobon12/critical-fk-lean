import CriticalFK.P2264Start
import CriticalFK.P1648Outer

/-! P2264, part 7: the outer side of a slice of a requested ring, on the caller of this ring just after the jump. All labels are in the list of one side s; there the slot number c has a label
exactly for lo - e ≤ c < hi - e and c < N - 1 (e = 1 on the left, 0 on the right; N = number of outer bases; lo, hi = the two cuts) (`own_ev`). This gives `Base` (`own_base`) and `Point` at this cut (`own_point`). -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P2264
open I01 S08 S03 P799 P965 P1645 P872 P865 P1514 P1647 P1648 P1680 P2254
open P1681 (Legit Reach ringNum ringLen ring_limits)

/-- Shift of the slot numbers. -/
def ee : F14.Side → ℤ
  | .left => 1
  | .right => 0

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {m : MosaicMarks} {n n' : S12.Address} {h : ℕ}
  (Z : Sure p ω h m) {i : ℕ} {r : MosaicRequest} (hi : (mosaicRequests h)[i]? = some r) (hr : isRing r = true)
include Z hi hr

theorem own_ev : ∃ (s : F14.Side) (N : ℕ → ℕ), (∀ᶠ j in atTop, ∃ z e runs, jumpAt (p.finite j ω) (p.scale j) h m r.address i z e ∧ e.step = .face s runs ∧ N j = runs.length) ∧
    ∀ᶠ j in atTop, ∃ w, mosaicState (p.finite j ω) r.address (stp p ω h m r.address (.afterJump i) j) = some w ∧
      ⌊(N j : ℝ) * mosaicTime m (ringTimes r).1⌋₊ < ⌊(N j : ℝ) * mosaicTime m (ringTimes r).2⌋₊ ∧ ⌊(N j : ℝ) * mosaicTime m (ringTimes r).2⌋₊ ≤ N j ∧ 3 ≤ N j ∧
      lw p ω h m r.address s (.afterJump i) (.afterJump i) j = lw p ω h m r.address s (.beforeJump i) (.beforeJump i) j + N j - 2 ∧
      (∀ s', s' ≠ s → ∀ k d, ¬ Rel (w.frame.sideList s') (chartInterface (p.finite j ω) (p.scale j) h m (i, true, 0)) k d) ∧
      ∀ c d : ℤ, 0 ≤ c → ((c = 0 ∧ Has (chartInterface (p.finite j ω) (p.scale j) h m (i, true, 0)) w.frame.active d) ∨
          (1 ≤ c ∧ Rel (w.frame.sideList s) (chartInterface (p.finite j ω) (p.scale j) h m (i, true, 0)) ((w.frame.sideList s).length - c) d) ↔
        (⌊(N j : ℝ) * mosaicTime m (ringTimes r).1⌋₊ - ee s ≤ c ∧ c < ⌊(N j : ℝ) * mosaicTime m (ringTimes r).2⌋₊ - ee s ∧
          d = (if s = .left then 1 - (⌊(N j : ℝ) * mosaicTime m (ringTimes r).1⌋₊ : ℤ) else ⌊(N j : ℝ) * mosaicTime m (ringTimes r).2⌋₊ - 1) + (if s = .left then 1 else -1) * c) ∧ c < N j - 1) := by
  have E := Z.gen.env
  obtain ⟨s, hs⟩ := ring_side E hi hr
  obtain ⟨-, -, hcut⟩ := ring_times (m := m) hi hr
  have G : ∀ᶠ j in atTop, ∃ N : ℕ, ∃ z e runs, jumpAt (p.finite j ω) (p.scale j) h m r.address i z e ∧ e.step = .face s runs ∧ N = runs.length := by
    filter_upwards [ring_state E hi hr, hs] with j ⟨c, z, e, s', runs, h1, h2, h3, h4, h5, h6, h7, h8⟩ h9
    obtain ⟨runs', h10⟩ := h9 z e h3
    exact ⟨_, z, e, runs', h3, h10, rfl⟩
  obtain ⟨N, G⟩ := G.choice
  refine ⟨s, N, G, ?_⟩
  filter_upwards [ring_state E hi hr, E.set.legal.at hi, G] with j ⟨c, z, e, s', runs, h1, h2, h3, h4, h5, h6, h7, h8⟩ hv ⟨z', e', runs', g1, g2, g3⟩
  cases h3.1.symm.trans g1.1; cases h3.2.symm.trans g1.2; cases h7.symm.trans g2
  have hw := valid_state h1 h2 h5
  obtain ⟨-, f1, f2, -⟩ := face_eats h1 h2 h3.1 h3.2 h7 (by omega)
  obtain ⟨k1, k2, k3, k4, k5, k6⟩ := outer_one hi hr hv h1 h2 h3 h7 (by omega) hw h4
  obtain ⟨z₂, e₂, s₂, runs₂, q1, -, q3, klt, -⟩ := face_read hi hr hv
  cases h3.1.symm.trans q1.1; cases h3.2.symm.trans q1.2; cases h7.symm.trans q3
  obtain ⟨hL, -, -⟩ := slot_place hw k3
  rw [hcut] at k1 k2 k5 klt
  rw [g3]
  refine ⟨_, h5, ?_, k2, h8, ?_, ?_, ?_⟩
  · exact klt
  · rw [lw_len, lw_len, sideLen_eq h5, sideLen_eq h3.1]; omega
  all_goals
    dsimp only at k1 k2 k5
    generalize ⌊(runs.length : ℝ) * mosaicTime m (ringTimes r).1⌋₊ = lo at *
    generalize ⌊(runs.length : ℝ) * mosaicTime m (ringTimes r).2⌋₊ = hi' at *
    have f3 : ∀ s, 0 ≤ ((e.after.frame.sideList s).length : ℤ) := fun s => by positivity
  · intro s' hs' k d a
    obtain ⟨⟨a, a0⟩, a1⟩ := (slot_rel hw k3 s' k d).1 a
    rw [k5, k5, k5] at a
    cases s <;> cases s' <;> simp only [ne_eq, not_true_eq_false, act0, low0, sg, SlotFrame.sideList, reduceCtorEq, ite_true, ite_false] at f1 a a1 hs' <;> omega
  · intro c d hc
    rw [slot_rel hw k3, k5, k5, k5, ← rel_at k3, k5]
    cases s <;> simp only [act0, low0, sg, ee, SlotFrame.sideList, reduceCtorEq, ite_true, ite_false] at f1 ⊢ <;> omega

/-- **Later landings are far from the cuts of the ring.** -/
theorem own_far {s : F14.Side} {N : ℕ → ℕ} (hN : ∀ᶠ j in atTop, ∃ z e runs, jumpAt (p.finite j ω) (p.scale j) h m r.address i z e ∧ e.step = .face s runs ∧ N j = runs.length)
    (hL : ∀ᶠ j in atTop, lw p ω h m r.address s (.afterJump i) (.afterJump i) j = lw p ω h m r.address s (.beforeJump i) (.beforeJump i) j + N j - 2)
    {i' : ℕ} (hb : IsCut h r.address (.beforeJump i')) (hc : IsCut h r.address (.afterJump i'))
    (hlt : ∀ᶠ j in atTop, stp p ω h m r.address (.afterJump i) j < stp p ω h m r.address (.beforeJump i') j)
    (hs : ∀ᶠ j in atTop, lw p ω h m r.address s (.afterJump i') (.afterJump i') j < lw p ω h m r.address s (.beforeJump i') (.beforeJump i') j)
    {t : MosaicTime} (ht : RingCut h i r.address t) (a : ℤ) :
    KK p ω h m r.address (fun j => (⌊(N j : ℝ) * mosaicTime m t⌋₊ : ℤ)) ∧ ∃ c : ℝ, c ≠ 0 ∧ Tendsto (fun j => (((⌊(N j : ℝ) * mosaicTime m t⌋₊ : ℤ) + a -
      (lw p ω h m r.address s (.afterJump i) (.afterJump i) j - lw p ω h m r.address s (.afterJump i') (.afterJump i') j) : ℤ) : ℝ) / p.scale j) atTop (𝓝 c) := by
  have E := Z.gen.env
  have hj := (ring_jump hr).1
  have hP := Z.gen.scale
  have cb : IsCut h r.address (.beforeJump i) := .before hi rfl hj
  have ca : IsCut h r.address (.afterJump i) := .after hi rfl hj
  have hn : Here p ω r.address := (trace_pos E (jump_named E hi hj)).mono fun j ⟨c, h1, _⟩ => ⟨c, h1⟩
  have C := cls E.set r.address
  have k0 : K0 p ω h m r.address fun j => lw p ω h m r.address s (.afterJump i') (.afterJump i') j - lw p ω h m r.address s (.afterJump i) (.afterJump i) j :=
    (Seen.low hc hc).sub (.low ca ca)
  have kN : KK p ω h m r.address fun j => (N j : ℤ) :=
    C.congr (C.addc (C.sub (.low (s := s) ca ca) (.low (s := s) cb cb)) 2) (hL.mono fun j hj => by simp only [lw] at hj ⊢; omega)
  have ky : KK p ω h m r.address (fun j => (⌊(N j : ℝ) * mosaicTime m t⌋₊ : ℤ)) :=
    C.congr (C.sub (C.add (.low (s := s) cb cb) kN) (seen_slice E.set ht hN)) (.of_forall fun j => by ring)
  have land := fun u (hu : IsCut h r.address u) (hle : ∀ᶠ j in atTop, stp p ω h m r.address u j ≤ stp p ω h m r.address (.beforeJump i') j) =>
    Z.way.land r.address u u s i' hn (.one hu) hb hle (hs.mono fun j hj => hj.ne)
  have hba : ∀ᶠ j in atTop, stp p ω h m r.address (.beforeJump i) j ≤ stp p ω h m r.address (.beforeJump i') j := by
    filter_upwards [hlt, jump_ev E hi rfl hj] with j a ⟨_, _, _, _, _, _, _, b, _⟩; omega
  refine ⟨ky, far Z ((ky.addc a).sub ((all_true k0).zsmul (-1)) |>.congr (.of_forall fun j => by ring)) fun ⟨b, hf⟩ => ?_⟩
  -- a landing at a fixed distance from an earlier length
  have no : ∀ u, IsCut h r.address u → (∀ᶠ j in atTop, stp p ω h m r.address u j ≤ stp p ω h m r.address (.beforeJump i') j) →
      ¬ Fixed fun j => lw p ω h m r.address s (.afterJump i') (.afterJump i') j - lw p ω h m r.address s u u j := fun u hu hle hfix => by
    obtain ⟨c, hc, hl⟩ := land u hu hle
    exact hc (tendsto_nhds_unique hl (fixed_limit hP hfix))
  rcases ring_ends E.set.legal ht with rfl | rfl | ⟨ε, a', b', hr', hab, hneu⟩
  · refine no _ ca (hlt.mono fun j hj => hj.le) ⟨b - a, hf.mono fun j hj => ?_⟩
    simp only [mosaicTime, mul_zero, Nat.floor_zero, Nat.cast_zero] at hj ⊢; omega
  · refine no _ cb hba ⟨b - a - 2, ?_⟩
    filter_upwards [hf, hL] with j h1 h2
    simp only [mosaicTime, mul_one, Nat.floor_natCast] at h1 ⊢; omega
  · have hleg : Legit p ω h r.address (1, false, i, t) := ⟨⟨_, hr', .inr ⟨_, ε, a', b', rfl⟩, by simpa [MosaicRequest.times] using hab⟩, hneu, .outside Z.ring.ready hr' hn⟩
    have e : ∀ᶠ j in atTop, ringNum (p.finite j ω) (p.scale j) h m false i t = ⌊(N j : ℝ) * mosaicTime m t⌋₊ := by
      filter_upwards [hN] with j ⟨z, e, runs, h1, h2, h3⟩
      simp only [ringNum, P1681.ringLen_chunk hr' h1 h2, h3, Bool.false_eq_true, ite_false]
    have h0 := marks_off Z.ring k0 1 [(1, false, i, t)] le_rfl (by simpa using hleg) ⟨b - a, by
      filter_upwards [hf, e] with j h1 h2
      simp only [P1681.numSum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2] at h1 ⊢; omega⟩
    obtain ⟨y, hy, -, hy2⟩ := ring_limits Z.ring.ready Z.ring.slice Z.ring.legal hr' (.inr ⟨_, ε, a', b', rfl⟩)
    obtain ⟨t0, t1, -⟩ := Z.ring.times hleg
    have pos : 0 < mosaicTime m t := by
      obtain ⟨j, hv⟩ := (E.set.legal.at hr').exists
      have h1 := hv.2.2.2
      rw [P562.readMosaicPiece_request] at h1
      have h2 : t.Interior m := by rcases hab with rfl | rfl; exacts [h1.2.1, h1.2.2.1]
      obtain ⟨lo, hi, k, rfl⟩ := hneu
      exact h2.1.trans_lt h2.2.2.1
    refine (mul_pos hy pos).ne' (tendsto_nhds_unique (hy2 false t t0 t1) ((tendsto_const_nhds (x := (0 : ℝ))).congr' (h0.mono fun j hj => ?_)))
    simp only [P1681.numSum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at hj
    have : ringNum (p.finite j ω) (p.scale j) h m false i t = 0 := by omega
    dsimp only; rw [this]; simp

/-- A cut of the ring is its begin, or of the order of the scale; the ring itself is so. -/
theorem own_pos {s : F14.Side} {N : ℕ → ℕ} (hN : ∀ᶠ j in atTop, ∃ z e runs, jumpAt (p.finite j ω) (p.scale j) h m r.address i z e ∧ e.step = .face s runs ∧ N j = runs.length)
    (hL : ∀ᶠ j in atTop, 3 ≤ N j ∧ lw p ω h m r.address s (.afterJump i) (.afterJump i) j = lw p ω h m r.address s (.beforeJump i) (.beforeJump i) j + N j - 2) :
    (∃ c : ℝ, 0 < c ∧ Tendsto (fun j => (((N j : ℕ) : ℤ) : ℝ) / p.scale j) atTop (𝓝 c)) ∧
    ∀ t, RingCut h i r.address t → t = .start ∨ ∃ c : ℝ, 0 < c ∧ Tendsto (fun j => ((⌊(N j : ℝ) * mosaicTime m t⌋₊ : ℤ) : ℝ) / p.scale j) atTop (𝓝 c) := by
  have E := Z.gen.env
  have hj := (ring_jump hr).1
  have hP := Z.gen.scale
  have cb : IsCut h r.address (.beforeJump i) := .before hi rfl hj
  have hn : Here p ω r.address := (trace_pos E (jump_named E hi hj)).mono fun j ⟨c, h1, _⟩ => ⟨c, h1⟩
  have k : ∃ c : ℝ, 0 < c ∧ Tendsto (fun j => (((N j : ℕ) : ℤ) : ℝ) / p.scale j) atTop (𝓝 c) := by
    obtain ⟨c, hc, h1⟩ := Z.way.land r.address (.beforeJump i) (.beforeJump i) s i hn (.one cb) cb (.of_forall fun _ => le_rfl) (hL.mono fun j ⟨h1, h2⟩ => by omega)
    have h2 := h1.add ((tendsto_const_nhds (x := (2 : ℝ))).div_atTop hP)
    rw [add_zero] at h2
    have h3 : Tendsto (fun j => (((N j : ℕ) : ℤ) : ℝ) / p.scale j) atTop (𝓝 c) := h2.congr' (hL.mono fun j ⟨_, h3⟩ => by
      rw [h3]; push_cast; ring)
    exact ⟨c, lt_of_le_of_ne (ge_of_tendsto h3 ((hP.eventually_gt_atTop 0).mono fun j hj => div_nonneg (by positivity) hj.le)) hc.symm, h3⟩
  refine ⟨k, fun t ht => ?_⟩
  rcases ring_ends E.set.legal ht with rfl | rfl | ⟨ε, a', b', hr', hab, hneu⟩
  · exact .inl rfl
  · refine .inr ?_
    simpa only [mosaicTime, mul_one, Nat.floor_natCast] using k
  · refine .inr ?_
    have hleg : Legit p ω h r.address (1, false, i, t) := ⟨⟨_, hr', .inr ⟨_, ε, a', b', rfl⟩, by simpa [MosaicRequest.times] using hab⟩, hneu, .outside Z.ring.ready hr' hn⟩
    obtain ⟨y, hy, -, hy2⟩ := ring_limits Z.ring.ready Z.ring.slice Z.ring.legal hr' (.inr ⟨_, ε, a', b', rfl⟩)
    obtain ⟨t0, t1, -⟩ := Z.ring.times hleg
    have pos : 0 < mosaicTime m t := by
      obtain ⟨j, hv⟩ := (E.set.legal.at hr').exists
      have h1 := hv.2.2.2
      rw [P562.readMosaicPiece_request] at h1
      have h2 : t.Interior m := by rcases hab with rfl | rfl; exacts [h1.2.1, h1.2.2.1]
      obtain ⟨lo, hi, k, rfl⟩ := hneu
      exact h2.1.trans_lt h2.2.2.1
    refine ⟨_, mul_pos hy pos, (hy2 false t t0 t1).congr' ?_⟩
    filter_upwards [hN] with j ⟨z, e, runs, h1, h2, h3⟩
    simp only [ringNum, P1681.ringLen_chunk hr' h1 h2, h3, Bool.false_eq_true, ite_false, Int.cast_natCast]

/-- **The slice at the cut just after its own jump.** -/
theorem own_point : Point p ω h m (fun j => chartInterface (p.finite j ω) (p.scale j) h m (i, true, 0)) r.address (.afterJump i) := by
  have hP := Z.gen.scale
  obtain ⟨s, N, hN, ev⟩ := own_ev Z hi hr
  obtain ⟨c1, c2, -⟩ := ring_times (m := m) hi hr
  have hL : ∀ᶠ j in atTop, 3 ≤ N j ∧ lw p ω h m r.address s (.afterJump i) (.afterJump i) j = lw p ω h m r.address s (.beforeJump i) (.beforeJump i) j + N j - 2 :=
    ev.mono fun j ⟨w, _, _, _, h1, h2, _⟩ => ⟨h1, h2⟩
  obtain ⟨⟨l, hl, hl'⟩, hcut⟩ := own_pos Z hi hr hN hL
  refine ⟨s, ?_, fun s' hs' => ⟨1, one_pos, ?_⟩⟩
  · rcases hcut _ c1 with h0 | ⟨a, ha, ha'⟩
    · rcases hcut _ c2 with h2 | ⟨a, ha, ha'⟩
      · obtain ⟨j, w, _, h3, _⟩ := ev.exists
        rw [h0, h2] at h3; exact absurd h3 (lt_irrefl _)
      · refine ⟨min (l / 4) (a / 4), by positivity, .inr ⟨if s = .left then 1 else -1, fun j => if s = .left then 1 - (⌊(N j : ℝ) * mosaicTime m (ringTimes r).1⌋₊ : ℤ) else ⌊(N j : ℝ) * mosaicTime m (ringTimes r).2⌋₊ - 1,
          if s = .left then 0 else a, by split_ifs <;> simp, ?_, ?_⟩⟩
        · split_ifs with h3
          · refine ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hP).congr fun j => ?_
            rw [h0]; simp [mosaicTime]
          · have h4 := ha'.sub ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hP)
            rw [sub_zero] at h4
            exact h4.congr fun j => by push_cast; ring
        · filter_upwards [ev, above hP hl hl' 1, above hP ha ha' 1, hP.eventually_ge_atTop 0] with j ⟨w, h3, h4, h5, h6, h7, h8, h9⟩ k1 k2 k3 c d hc hc'
          have k1 := k1 c (hc'.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) k3))
          have k2 := k2 c (hc'.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) k3))
          unfold SlotAt
          rw [AtS.iff h3, h9 c d hc]
          have e1 : ⌊(N j : ℝ) * mosaicTime m (ringTimes r).1⌋₊ = 0 := by rw [h0]; simp [mosaicTime]
          rw [e1]
          have e2 : 0 ≤ ee s ∧ ee s ≤ 1 := by cases s <;> simp [ee]
          constructor
          · exact fun h => h.1.2.2
          · exact fun h => ⟨⟨by push_cast; omega, by omega, h⟩, by omega⟩
    · refine ⟨a / 4, by positivity, .inl ?_⟩
      filter_upwards [ev, above hP ha ha' 1] with j ⟨w, h3, h4, h5, h6, h7, h8, h9⟩ k1 c d hc hc' hS
      unfold SlotAt at hS
      rw [AtS.iff h3, h9 c d hc] at hS
      have := k1 c hc'
      have e2 : 0 ≤ ee s ∧ ee s ≤ 1 := by cases s <;> simp [ee]
      have := hS.1.1
      omega
  · filter_upwards [ev] with j ⟨w, h3, h4, h5, h6, h7, h8, h9⟩ c d hc _ hS
    unfold SlotAt at hS
    rw [AtS.iff h3] at hS
    rcases hS with ⟨h, _⟩ | ⟨_, h⟩
    · omega
    · exact h8 s' hs' _ _ h

/-- **The slice is a base just after its own jump.** -/
theorem own_base : Base p ω h m (fun j => chartInterface (p.finite j ω) (p.scale j) h m (i, true, 0)) r.address (.afterJump i) := by
  have E := Z.gen.env
  have hP := Z.gen.scale
  have hj := (ring_jump hr).1
  have T := typ_of E.set
  have cb : IsCut h r.address (.beforeJump i) := .before hi rfl hj
  have ca : IsCut h r.address (.afterJump i) := .after hi rfl hj
  have hnn := jump_named E hi hj
  have hn : Here p ω r.address := (trace_pos E hnn).mono fun j ⟨c, h1, _⟩ => ⟨c, h1⟩
  refine ⟨outer_anch E hi hr, fun i' hb hle => ?_, fun i' s' hb hc hlt hs c ρ hρ => ?_⟩
  · obtain ⟨r', hi', ha', hj'⟩ := req_of Z (.inl hb)
    have V := jump_vl E hi hj
    have V' := jump_vl E hi' hj'
    rw [ha'] at V'
    rcases order T hnn (u := .last i) (w := .first i') ⟨r, hi, rfl, .inr (.inl hj)⟩ ⟨r', hi', ha', .inr (.inl hj')⟩ with k | k | k
    · filter_upwards [k, V, V'] with j a b c; omega
    · refine (P2261.not_next E hi' ha' hj' hi rfl hj ?_).elim
      filter_upwards [k, V, V'] with j a b c; omega
    · obtain ⟨j, a, b, c, d⟩ := (k.and (V.and (V'.and hle))).exists
      omega
  obtain ⟨s, N, hN, ev⟩ := own_ev Z hi hr
  by_cases h0 : s' = s
  swap
  · refine ⟨1, one_pos, .inl ?_⟩
    filter_upwards [ev] with j ⟨w, h3, h4, h5, h6, h7, h8, h9⟩ k d _ _ hS
    rw [AtS.iff h3] at hS
    exact h8 s' h0 _ _ hS
  subst h0
  obtain ⟨c1, c2, -⟩ := ring_times (m := m) hi hr
  have hL := ev.mono fun j ⟨w, _, _, _, _, h2, _⟩ => h2
  have hba : ∀ᶠ j in atTop, stp p ω h m r.address (.beforeJump i) j ≤ stp p ω h m r.address (.beforeJump i') j := by
    filter_upwards [hlt, jump_ev E hi rfl hj] with j a ⟨_, _, _, _, _, _, _, b, _⟩; omega
  have f1 := own_far Z hi hr hN hL hb hc hlt hs c1 (c - ee s')
  have f2 := own_far Z hi hr hN hL hb hc hlt hs c2 (c - ee s')
  -- the slot number of the landing
  set Y : ℕ → ℤ := fun j => lw p ω h m r.address s' (.afterJump i) (.afterJump i) j - lw p ω h m r.address s' (.afterJump i') (.afterJump i') j - c with hY
  have kY : KK p ω h m r.address Y := ((Seen.low (s := s') ca ca).sub (.low (s := s') hc hc)).addc (-c)
  have land := fun u (hu : IsCut h r.address u) (hle : ∀ᶠ j in atTop, stp p ω h m r.address u j ≤ stp p ω h m r.address (.beforeJump i') j) (a : ℤ) =>
    (show ∃ b : ℝ, b ≠ 0 ∧ Tendsto (fun j => ((lw p ω h m r.address s' (.afterJump i') (.afterJump i') j - lw p ω h m r.address s' u u j + a : ℤ) : ℝ) / p.scale j) atTop (𝓝 b) by
      obtain ⟨b, h1, h2⟩ := Z.way.land r.address u u s' i' hn (.one hu) hb hle (hs.mono fun j hj => hj.ne)
      have h3 := h2.add ((tendsto_const_nhds (x := (a : ℝ))).div_atTop hP)
      rw [add_zero] at h3
      exact ⟨b, h1, h3.congr fun j => by push_cast; ring⟩)
  have hσ : -ρ = 1 ∨ -ρ = -1 := by omega
  set D : ℕ → ℤ := fun j => if s' = .left then 1 - (⌊(N j : ℝ) * mosaicTime m (ringTimes r).1⌋₊ : ℤ) else ⌊(N j : ℝ) * mosaicTime m (ringTimes r).2⌋₊ - 1 with hD
  have kD : KK p ω h m r.address D := by
    rw [hD]; split_ifs
    · exact ((Seen.const _ 1).sub f1.1)
    · exact f2.1.addc (-1)
  have hτ : (if s' = .left then (1 : ℤ) else -1) = 1 ∨ (if s' = .left then (1 : ℤ) else -1) = -1 := by split_ifs <;> simp
  have T1 := tap_arcs hP hτ hσ (lim Z kY) (L := [(fun j => (⌊(N j : ℝ) * mosaicTime m (ringTimes r).1⌋₊ : ℤ) - ee s', fun j => (⌊(N j : ℝ) * mosaicTime m (ringTimes r).2⌋₊ : ℤ) - ee s', D)])
    (R := fun j k d => (⌊(N j : ℝ) * mosaicTime m (ringTimes r).1⌋₊ : ℤ) - ee s' ≤ k ∧ k < ⌊(N j : ℝ) * mosaicTime m (ringTimes r).2⌋₊ - ee s' ∧ d = D j + (if s' = .left then 1 else -1) * k)
    (by
      simp only [List.mem_singleton, forall_eq]
      refine ⟨?_, ?_, lim Z kD⟩
      · obtain ⟨b, h1, h2⟩ := f1.2
        exact ⟨b, h1, h2.congr fun j => by congr 2; rw [hY]; ring⟩
      · obtain ⟨b, h1, h2⟩ := f2.2
        exact ⟨b, h1, h2.congr fun j => by congr 2; rw [hY]; ring⟩)
    (.of_forall fun j k d => by simp) (.of_forall fun j k d d' a b => by rw [a.2.2, b.2.2])
  have T2 := T1.cut hP (R := fun j k d => (⌊(N j : ℝ) * mosaicTime m (ringTimes r).1⌋₊ : ℤ) - ee s' ≤ k ∧ k < ⌊(N j : ℝ) * mosaicTime m (ringTimes r).2⌋₊ - ee s' ∧ d = D j + (if s' = .left then 1 else -1) * k)
    hσ (M := fun j => (N j : ℤ) - 1) (by
      obtain ⟨b, h1, h2⟩ := land _ cb hba (c + 1)
      exact ⟨b, h1, h2.congr' (hL.mono fun j hj => by congr 2; rw [hY]; dsimp only; omega)⟩)
  obtain ⟨δ, h1, h2⟩ := end_side hP (y := fun _ => 1) (X := Y) (by
    obtain ⟨b, h1, h2⟩ := land _ ca (hlt.mono fun j hj => hj.le) (c + 1)
    exact ⟨b, h1, h2.congr fun j => by congr 2; rw [hY]; ring⟩)
  have small : ∀ {j} {k : ℤ}, 0 ≤ k → (k : ℝ) ≤ δ * p.scale j → |((-ρ * k : ℤ) : ℝ)| ≤ δ * p.scale j := fun {j k} a b => by
    have : (0 : ℝ) ≤ k := by exact_mod_cast a
    rcases hρ with rfl | rfl <;> push_cast <;> simp [abs_of_nonneg this, b]
  rcases h2 with h2 | h2
  · refine T2.congr hP ⟨δ, h1, ?_⟩
    filter_upwards [ev, h2] with j ⟨w, h3, h4, h5, h6, h7, h8, h9⟩ g k d hk hk'
    have g := g _ (small hk hk')
    have e : lw p ω h m r.address s' (.afterJump i') (.afterJump i') j + c + ρ * k = (w.frame.sideList s').length - (Y j + -ρ * k) := by
      rw [← sideLen_eq h3, ← lw_len, hY]; ring
    have h9 := h9 (Y j + -ρ * k) d (by omega)
    rw [AtS.iff h3, e]
    rw [show (_ : Prop) = _ from propext h9.symm]
    constructor
    · rintro (⟨h, _⟩ | ⟨_, h⟩)
      · omega
      · exact h
    · exact fun h => .inr ⟨by omega, h⟩
  · refine ⟨δ, h1, .inl ?_⟩
    filter_upwards [ev, h2] with j ⟨w, h3, h4, h5, h6, h7, h8, h9⟩ g k d hk hk' hS
    have g := g _ (small hk hk')
    rw [AtS.iff h3] at hS
    obtain ⟨q, q1, q2⟩ := hS.nat
    have e : lw p ω h m r.address s' (.afterJump i') (.afterJump i') j + c + ρ * k = (w.frame.sideList s').length - (Y j + -ρ * k) := by
      rw [← sideLen_eq h3, ← lw_len, hY]; ring
    omega

end CriticalFK.P2264
