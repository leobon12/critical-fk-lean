import CriticalFK.P1338Cut
import CriticalFK.P1648Outer

/-! P1338: the labels of a sweep, and **the outer side of a slice of a designated ring**, are long runs on the two sides of the caller. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1338
open I01 S08 S03 P799 P965 P1645 P872 P865 P1514 P1647 P1648 P1680
open P1681 (ringNum ringLen Legit Cuts Reach evalW numSum Word Atom Clock)

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {m : MosaicMarks} {n n' : S12.Address} {h : ℕ}

/-- **The labels of a sweep.** -/
theorem sweep_fat (G : Good p ω h m) {i0 : ℕ} {t u : MosaicTime} (hi : (mosaicRequests h)[i0]? = some (.sweep n t u)) (s0 : F14.Side) :
    FatS p ω h m (fun j => newLabels (p.finite j ω) (p.scale j) h m n t u s0) n u := by
  have hm := List.mem_of_getElem? hi
  have ct : IsCut h n t := .sweep_first hm
  have cu : IsCut h n u := .sweep_last hm
  have st := sweep_states G.env hi
  have hn : Here p ω n := st.mono fun j ⟨c, _, _, h1, _⟩ => ⟨c, h1⟩
  refine ⟨sweep_anch G.env hi s0, fun s => ?_⟩
  have H : Ends p ω h m n s (lows p ω h m n s ∪ ∅) := G.ends hn s (V := ∅) (by simp) (by intro x hx; cases hx) (by simp)
  refine ⟨_, H, ?_⟩
  by_cases hs : s = s0
  · subst hs
    refine .one (H.low t u ct cu) (H.len cu) ?_
    filter_upwards [st] with j ⟨c, z, w, h1, h2, h3, h4, h5⟩ k
    simp only [AtS.iff h4, (sweep_side h1 h2 h5.le h3 h4 s (newLabels_eq h3 h4)).2.1, true_and]
    exact ⟨fun ⟨d, h6, h7, _⟩ => ⟨h6, h7⟩, fun ⟨h6, h7⟩ => ⟨_, h6, h7, rfl⟩⟩
  · refine .none ?_
    filter_upwards [st] with j ⟨c, z, w, h1, h2, h3, h4, h5⟩ k ⟨d, hd⟩
    rw [AtS.iff h4, (sweep_side h1 h2 h5.le h3 h4 s0 (newLabels_eq h3 h4)).2.1] at hd
    exact hs hd.1

/-- **One number of a ring is not a sum of least lengths.** -/
theorem Good.no_ring (G : Good p ω h m) {w : Word} (hw : ∀ a ∈ w, Clock h a.2)
    (hs : Seen false (fun j => p.finite j ω) p.scale h m n (fun j => evalW (p.finite j ω) (p.scale j) h m w)) {b : Bool} {i : ℕ} {t : MosaicTime}
    (hl : Legit p ω h n (1, b, i, t)) : ¬ Fixed fun j => evalW (p.finite j ω) (p.scale j) h m w - ringNum (p.finite j ω) (p.scale j) h m b i t := by
  intro hx
  have h1 := fixed_limit G.line.ready.base.scale hx
  have hl' : Legit p ω h n (-1, b, i, t) := hl
  have h2 := strip G.ring hw hs 1 [(-1, b, i, t)] le_rfl (by simpa using hl') (h1.congr fun j => by simp [numSum, sub_eq_add_neg])
  obtain ⟨⟨r, hr, hc, ht⟩, -, -⟩ := id hl
  obtain ⟨y, hy, -, hy2⟩ := P1681.ring_limits G.ring.ready G.ring.slice G.ring.legal hr hc
  obtain ⟨t0, t1⟩ := G.mark_time hl
  have h3 := tendsto_nhds_unique ((h2.sub h1).congr fun j => by push_cast; ring) (hy2 b t t0.le t1.le)
  rw [sub_zero] at h3
  exact (mul_pos hy t0).ne h3

/-- One sample: the outer labels on the sides. `H` is the length of the side of the ring after the step, `M` the number of outer bases. -/
theorem outer_sides {k : ℕ+} {M : ST1.Decorated k} {w : PeelState M} (hw : w.Valid) {S : List (ℕ × ℕ)} {s : F14.Side} {N lo hi : ℕ} (h1 : lo ≤ hi) (h2 : hi ≤ N) (h3 : 2 ≤ N)
    (h4 : N ≤ (w.frame.sideList s).length + 2) (ha : w.disk.boundary[act0 s N]? = some w.frame.active)
    (hr : ∀ k d, Rel w.disk.boundary S k d ↔ max (low0 s N lo hi : ℤ) 1 - 1 ≤ k ∧ k < (low0 s N lo hi : ℤ) + (hi - lo : ℕ) - 1 ∧ d = 1 - (low0 s N lo hi : ℤ) + 1 * k)
    (s' : F14.Side) (k : ℤ) : (∃ d, Rel (w.frame.sideList s') S k d) ↔ s' = s ∧ (0 ≤ k ∧ k < (w.frame.sideList s).length) ∧
      (if s = .left then ((w.frame.sideList s).length + 2 - hi ≤ k ∧ k < (w.frame.sideList s).length + 2 - lo : Prop) else
        max ((w.frame.sideList s).length + 1 - hi : ℤ) ((w.frame.sideList s).length + 2 - N) ≤ k ∧ k < (w.frame.sideList s).length + 1 - lo) := by
  have hL := (slot_place hw ha).1
  have e : (∃ d, Rel (w.frame.sideList s') S k d) ↔ ∃ x : ℤ, (x = act0 s N - sg s' * (w.frame.sideList s').length + sg s' * k ∨
      x = act0 s N - sg s' * (w.frame.sideList s').length + w.disk.boundary.length + sg s' * k ∨
      x = act0 s N - sg s' * (w.frame.sideList s').length - w.disk.boundary.length + sg s' * k) ∧
      (max (low0 s N lo hi : ℤ) 1 - 1 ≤ x ∧ x < (low0 s N lo hi : ℤ) + (hi - lo : ℕ) - 1) ∧ 0 ≤ k ∧ k < (w.frame.sideList s').length := by
    simp only [slot_rel hw ha, hr]
    constructor
    · rintro ⟨d, ⟨h5 | h5 | h5, h6⟩, h7⟩
      exacts [⟨_, .inl rfl, ⟨h5.1, h5.2.1⟩, h6, h7⟩, ⟨_, .inr (.inl rfl), ⟨h5.1, h5.2.1⟩, h6, h7⟩, ⟨_, .inr (.inr rfl), ⟨h5.1, h5.2.1⟩, h6, h7⟩]
    · rintro ⟨x, rfl | rfl | rfl, ⟨h5, h6⟩, h7, h8⟩
      exacts [⟨_, ⟨.inl ⟨h5, h6, rfl⟩, h7⟩, h8⟩, ⟨_, ⟨.inr (.inl ⟨h5, h6, rfl⟩), h7⟩, h8⟩, ⟨_, ⟨.inr (.inr ⟨h5, h6, rfl⟩), h7⟩, h8⟩]
  rw [e]
  cases s <;> cases s' <;> simp only [act0, low0, sg, SlotFrame.sideList, reduceCtorEq, ite_true, ite_false, true_and, false_and, iff_false] at h4 hL ⊢
  · constructor
    · rintro ⟨x, h5, h6, h7⟩; omega
    · rintro ⟨h5, h6⟩; exact ⟨_, .inl rfl, by omega, by omega⟩
  · rintro ⟨x, h5, h6, h7⟩; omega
  · rintro ⟨x, h5, h6, h7⟩; omega
  · constructor
    · rintro ⟨x, h5, h6, h7⟩; omega
    · rintro ⟨h5, h6⟩; exact ⟨_, .inl rfl, by omega, by omega⟩

/-- **The outer side of a slice.** -/
theorem outer_fat (G : Good p ω h m) {i : ℕ} {r : MosaicRequest} (hi : (mosaicRequests h)[i]? = some r) (hr : isRing r = true) :
    FatS p ω h m (fun j => chartInterface (p.finite j ω) (p.scale j) h m (i, true, 0)) r.address (.afterJump i) := by
  have E := G.env
  have Z := E.set
  have hj := (ring_jump hr).1
  have K := cls Z r.address
  obtain ⟨s, hs⟩ := ring_side E hi hr
  obtain ⟨c1, c2, hcut⟩ := ring_times (m := m) hi hr
  have ca : IsCut h r.address (.afterJump i) := .after hi rfl hj
  have cb : IsCut h r.address (.beforeJump i) := .before hi rfl hj
  let ln : Sq := fun j => sideLen (p.finite j ω) r.address (stp p ω h m r.address (.afterJump i) j) s
  let bf : Sq := fun j => sideLen (p.finite j ω) r.address (stp p ω h m r.address (.beforeJump i) j) s
  have A : ∀ᶠ j in atTop, ∃ N : ℕ, ∃ z e runs, jumpAt (p.finite j ω) (p.scale j) h m r.address i z e ∧ e.step = .face s runs ∧ N = runs.length ∧
      ln j + 2 = bf j + N ∧
      ⌊(N : ℝ) * mosaicTime m (ringTimes r).1⌋₊ < ⌊(N : ℝ) * mosaicTime m (ringTimes r).2⌋₊ ∧ ⌊(N : ℝ) * mosaicTime m (ringTimes r).2⌋₊ ≤ N ∧
      ∀ s' k, (∃ d, AtS p ω h m r.address (.afterJump i) j fun z => Rel (z.frame.sideList s') (chartInterface (p.finite j ω) (p.scale j) h m (i, true, 0)) k d) ↔
        s' = s ∧ (0 ≤ k ∧ k < ln j) ∧ (if s = .left then (ln j + 2 - ⌊(N : ℝ) * mosaicTime m (ringTimes r).2⌋₊ ≤ k ∧ k < ln j + 2 - ⌊(N : ℝ) * mosaicTime m (ringTimes r).1⌋₊ : Prop) else
          max (ln j + 1 - ⌊(N : ℝ) * mosaicTime m (ringTimes r).2⌋₊) (ln j + 2 - N) ≤ k ∧ k < ln j + 1 - ⌊(N : ℝ) * mosaicTime m (ringTimes r).1⌋₊) := by
    filter_upwards [ring_state E hi hr, E.set.legal.at hi, hs] with j ⟨c, z, e, s', runs, h1, h2, h3, h4, h5, h6, h7, h8⟩ hv h9
    obtain ⟨runs', h10⟩ := h9 z e h3
    cases h7.symm.trans h10
    have hw := valid_state h1 h2 h5
    obtain ⟨-, f1, -⟩ := face_eats h1 h2 h3.1 h3.2 h7 (by omega)
    obtain ⟨k1, k2, k3, k4, k5, k6⟩ := outer_one hi hr hv h1 h2 h3 h7 (by omega) hw h4
    obtain ⟨_, _, _, _, l1, -, l3, l4, -⟩ := face_read hi hr hv
    cases h3.1.symm.trans l1.1; cases h3.2.symm.trans l1.2; cases h7.symm.trans l3
    rw [hcut] at k1 k2 k5 l4
    have e1 : ln j = (e.after.frame.sideList s).length := by simp only [ln]; rw [sideLen_eq h5]
    have e2 : bf j = (z.frame.sideList s).length := by simp only [bf]; rw [sideLen_eq h3.1]
    refine ⟨runs.length, z, e, runs, h3, h7, rfl, by rw [e1, e2]; omega, l4, k2, fun s' k => ?_⟩
    simp only [AtS.iff h5, e1]
    exact outer_sides hw k1 k2 (by omega) (by omega) k3 k5 s' k
  obtain ⟨N, A⟩ := A.choice
  have hNj : ∀ᶠ j in atTop, ∃ z e runs, jumpAt (p.finite j ω) (p.scale j) h m r.address i z e ∧ e.step = .face s runs ∧ N j = runs.length := by
    filter_upwards [A] with j ⟨z, e, runs, h3, h5, h6, _⟩; exact ⟨z, e, runs, h3, h5, h6⟩
  have hn : Here p ω r.address := (trace_pos E (jump_named E hi hj)).mono fun j ⟨c, h1, _⟩ => ⟨c, h1⟩
  have kN : KK p ω h m r.address fun j => (N j : ℤ) := by
    refine K.congr (K.addc (K.sub (seen_len ca s) (seen_len cb s)) 2) ?_
    filter_upwards [A] with j ⟨z, e, runs, _, _, _, h1, _⟩
    simp only [ln, bf] at h1; omega
  have kt : ∀ t, RingCut h i r.address t → KK p ω h m r.address fun j => (⌊(N j : ℝ) * mosaicTime m t⌋₊ : ℤ) := fun t ht =>
    K.congr (K.sub (K.add (seen_len cb s) kN) (seen_slice Z ht hNj)) (.of_forall fun j => by simp only [lowAt]; rw [low_self]; ring)
  -- the marks
  let c0 : ℤ := if s = .left then 2 else 1
  let cut : MosaicTime → Sq := fun t j => ln j + c0 - ⌊(N j : ℝ) * mosaicTime m t⌋₊
  let V : Set Sq := {x | ∃ t, (t = (ringTimes r).1 ∨ t = (ringTimes r).2) ∧ Neutral t ∧ x = cut t}
  have hRC : ∀ t, (t = (ringTimes r).1 ∨ t = (ringTimes r).2) → RingCut h i r.address t := by rintro t (rfl | rfl); exacts [c1, c2]
  have leg : ∀ t, (t = (ringTimes r).1 ∨ t = (ringTimes r).2) → Neutral t → Legit p ω h r.address (1, false, i, t) ∧
      ∀ᶠ j in atTop, (ringNum (p.finite j ω) (p.scale j) h m false i t : ℤ) = ⌊(N j : ℝ) * mosaicTime m t⌋₊ := by
    intro t ht hneu
    rcases ring_ends Z.legal (hRC t ht) with rfl | rfl | ⟨ε, a, b, hr', ht', -⟩
    · obtain ⟨_, _, _, h⟩ := hneu; cases h
    · obtain ⟨_, _, _, h⟩ := hneu; cases h
    · refine ⟨⟨⟨_, hr', .inr ⟨_, _, _, _, rfl⟩, by simpa [MosaicRequest.times] using ht'⟩, hneu, Reach.outside G.line.ready hr' hn⟩, ?_⟩
      filter_upwards [hNj] with j ⟨z, e, runs, h1, h2, h3⟩
      simp only [ringNum, P1681.ringLen_chunk hr' h1 h2, h3, Bool.false_eq_true, ite_false]
  have hθ : mosaicTime m (ringTimes r).1 < mosaicTime m (ringTimes r).2 := by
    obtain ⟨j, z, e, runs, _, _, _, _, h1, _⟩ := A.exists
    by_contra hab
    exact absurd (Nat.floor_mono (mul_le_mul_of_nonneg_left (not_lt.1 hab) (Nat.cast_nonneg (N j)))) (not_le.2 h1)
  -- both marks
  have two : Neutral (ringTimes r).1 → Neutral (ringTimes r).2 → Sp (cut (ringTimes r).1) (cut (ringTimes r).2) := by
    intro n1 n2
    obtain ⟨l1, e1⟩ := leg _ (.inl rfl) n1
    obtain ⟨l2, e2⟩ := leg _ (.inr rfl) n2
    obtain ⟨⟨r', hr', hc', -⟩, -, -⟩ := id l1
    obtain ⟨y, hy, -, hy2⟩ := P1681.ring_limits G.ring.ready G.ring.slice G.ring.legal hr' hc'
    have g1 := G.mark_time l1
    have g2 := G.mark_time l2
    refine sp_of_lim G.line.ready.base.scale (c := y * mosaicTime m (ringTimes r).2 - y * mosaicTime m (ringTimes r).1)
      (sub_pos.2 (mul_lt_mul_of_pos_left hθ hy)).ne' ?_
    refine ((hy2 false _ g2.1.le g2.2.le).sub (hy2 false _ g1.1.le g1.2.le)).congr' ?_
    filter_upwards [e1, e2] with j a1 a2
    have : cut (ringTimes r).1 j - cut (ringTimes r).2 j = (ringNum (p.finite j ω) (p.scale j) h m false i (ringTimes r).2 : ℤ) -
        ringNum (p.finite j ω) (p.scale j) h m false i (ringTimes r).1 := by rw [a1, a2]; simp only [cut]; ring
    rw [this]; push_cast; ring
  have H : Ends p ω h m r.address s (lows p ω h m r.address s ∪ V) := by
    refine G.ends hn s ?_ ?_ ?_
    · rintro x ⟨t, ht, -, rfl⟩
      exact K.sub (K.addc (seen_len ca s) c0) (kt t (hRC t ht))
    · rintro x ⟨t, ht, hn1, rfl⟩ y ⟨t', ht', hn2, rfl⟩
      rcases ht with rfl | rfl <;> rcases ht' with rfl | rfl
      exacts [.refl _, two hn1 hn2, (two hn2 hn1).symm, .refl _]
    · rintro x ⟨t, ht, hn1, rfl⟩ y hy
      obtain ⟨hl, e1⟩ := leg t ht hn1
      refine sp_of_sharp (G.sharp (n := r.address) (.sub (K.sub (K.addc (seen_len ca s) c0) (kt t (hRC t ht))) (lows_kk y hy))) fun hx => (?_ : False).elim
      have el : ∀ j, (lowAt (fun j => p.finite j ω) p.scale h m r.address (.afterJump i) (.afterJump i) s j) = ln j := fun j => by
        simp only [lowAt, ln]; rw [low_self]
      rcases hy with rfl | ⟨t1, u1, ht1, hu1, rfl⟩
      · have ew : ∀ j, evalW (p.finite j ω) (p.scale j) h m [(1, Atom.low r.address (.afterJump i) (.afterJump i) s), (c0, .one)] = ln j + c0 := fun j => by
          rw [← el]; simp [evalW, Atom.num, lowAt]
        refine G.no_ring (n := r.address) (w := [(1, Atom.low r.address (.afterJump i) (.afterJump i) s), (c0, .one)])
          (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro a (rfl | rfl); exacts [⟨ca, ca⟩, trivial]) ?_ hl ?_
        · simp only [ew]
          exact (Seen.addc ((Seen.low (s := s) ca ca).congr (.of_forall el)) c0)
        · obtain ⟨d, hd⟩ := hx
          exact ⟨d, by filter_upwards [hd, e1] with j a1 a2; rw [ew, a2, ← a1]; simp only [cut]; ring⟩
      · have ew : ∀ j, evalW (p.finite j ω) (p.scale j) h m [(1, Atom.low r.address (.afterJump i) (.afterJump i) s), (c0, .one), (-1, .low r.address t1 u1 s)] =
            ln j + c0 - lowAt (fun j => p.finite j ω) p.scale h m r.address t1 u1 s j := fun j => by
          rw [← el]; simp [evalW, Atom.num, lowAt]; ring
        refine G.no_ring (n := r.address) (w := [(1, Atom.low r.address (.afterJump i) (.afterJump i) s), (c0, .one), (-1, .low r.address t1 u1 s)])
          (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro a (rfl | rfl | rfl); exacts [⟨ca, ca⟩, trivial, ⟨ht1, hu1⟩]) ?_ hl ?_
        · simp only [ew]
          exact (Seen.addc ((Seen.low (s := s) ca ca).congr (.of_forall el)) c0).sub (.low ht1 hu1)
        · obtain ⟨d, hd⟩ := hx
          exact ⟨d, by filter_upwards [hd, e1] with j a1 a2; rw [ew, a2, ← a1]; simp only [cut]; ring⟩
  -- a neutral cut is far from both ends of the ring
  have far : ∀ t, (t = (ringTimes r).1 ∨ t = (ringTimes r).2) → Neutral t → ∀ᶠ j in atTop,
      (2 : ℤ) ≤ ⌊(N j : ℝ) * mosaicTime m t⌋₊ ∧ (⌊(N j : ℝ) * mosaicTime m t⌋₊ : ℤ) + 2 ≤ N j := by
    intro t ht hneu
    obtain ⟨hl, e1⟩ := leg t ht hneu
    obtain ⟨⟨r', hr', hc', -⟩, -, -⟩ := id hl
    obtain ⟨y, hy, hy1, hy2⟩ := P1681.ring_limits G.ring.ready G.ring.slice G.ring.legal hr' hc'
    obtain ⟨t0, t1⟩ := G.mark_time hl
    have hP := G.line.ready.base.scale
    have a1 := tendsto_natCast_atTop_iff.1 (top_of hP (y := fun j => (ringNum (p.finite j ω) (p.scale j) h m false i t : ℤ)) (mul_pos hy t0)
      ((hy2 false t t0.le t1.le).congr fun j => by push_cast; rfl) |>.congr fun j => by push_cast; rfl)
    have a2 := tendsto_intCast_atTop_iff.1 (top_of hP (y := fun j => (ringLen (p.finite j ω) (p.scale j) h m i : ℤ) - ringNum (p.finite j ω) (p.scale j) h m false i t)
      (c := y - y * mosaicTime m t) (by nlinarith) ((hy1.sub (hy2 false t t0.le t1.le)).congr fun j => by push_cast; ring))
    rcases ring_ends Z.legal (hRC t ht) with rfl | rfl | ⟨ε, a, b, hr2, ht', -⟩
    · obtain ⟨_, _, _, h⟩ := hneu; cases h
    · obtain ⟨_, _, _, h⟩ := hneu; cases h
    filter_upwards [a1.eventually_ge_atTop 2, a2.eventually_ge_atTop 2, e1, hNj] with j b1 b2 b3 ⟨z, e, runs, b4, b5, b6⟩
    rw [P1681.ringLen_chunk hr2 b4 b5, ← b6] at b2
    omega
  refine ⟨outer_anch E hi hr, fun s' => ?_⟩
  by_cases hss : s' = s
  swap
  · refine ⟨_, G.ends hn s' (V := ∅) (by simp) (by intro x hx; cases hx) (by simp), .none ?_⟩
    filter_upwards [A] with j ⟨z, e, runs, _, _, _, _, _, _, h1⟩ k h2
    exact hss ((h1 s' k).1 h2).1
  subst hss
  refine ⟨_, H, ?_⟩
  -- the upper end
  have up : ∃ x ∈ lows p ω h m r.address s' ∪ V, ∀ᶠ j in atTop, x j = min (ln j) (ln j + c0 - ⌊(N j : ℝ) * mosaicTime m (ringTimes r).1⌋₊) := by
    rcases ring_ends Z.legal c1 with e1 | e1 | ⟨-, -, -, -, -, hneu⟩
    · refine ⟨_, H.len ca, .of_forall fun j => ?_⟩
      rw [e1]; simp only [mosaicTime, mul_zero, Nat.floor_zero, c0, ln]; split_ifs <;> omega
    · rw [e1] at hθ
      exact absurd hθ (not_lt.2 (by
        obtain ⟨j, z, e, runs, _, _, _, _, h1, h2, _⟩ := A.exists
        by_contra h3
        have h4 := not_le.1 h3
        rw [e1] at h1
        rw [show mosaicTime m .stop = 1 from rfl, mul_one, Nat.floor_natCast] at h1; omega))
    · refine ⟨cut (ringTimes r).1, .inr ⟨_, .inl rfl, hneu, rfl⟩, ?_⟩
      filter_upwards [far _ (.inl rfl) hneu] with j h1
      simp only [cut, c0]; split_ifs <;> omega
  have dn : ∃ x ∈ lows p ω h m r.address s' ∪ V, ∀ᶠ j in atTop, x j = max (ln j + c0 - ⌊(N j : ℝ) * mosaicTime m (ringTimes r).2⌋₊) (bf j) := by
    rcases ring_ends Z.legal c2 with e1 | e1 | ⟨-, -, -, -, -, hneu⟩
    · obtain ⟨j, z, e, runs, _, _, _, _, h1, _⟩ := A.exists
      rw [e1] at h1; simp [mosaicTime] at h1
    · refine ⟨_, H.len cb, ?_⟩
      filter_upwards [A] with j ⟨z, e, runs, _, _, _, h1, _⟩
      rw [e1]; simp only [mosaicTime, mul_one, Nat.floor_natCast]
      change bf j = _
      simp only [c0]; split_ifs <;> omega
    · refine ⟨cut (ringTimes r).2, .inr ⟨_, .inr rfl, hneu, rfl⟩, ?_⟩
      filter_upwards [far _ (.inr rfl) hneu, A] with j h1 ⟨z, e, runs, _, _, _, h2, _⟩
      simp only [cut, c0]; split_ifs <;> omega
  obtain ⟨x, hx, ex⟩ := up
  obtain ⟨y, hy, ey⟩ := dn
  refine .one hy hx ?_
  filter_upwards [A, ex, ey] with j ⟨z, e, runs, _, _, _, h1, h2, h3, h4⟩ h5 h6 k
  have hb : 0 ≤ bf j := by simp only [bf]; omega
  rw [h4, h5, h6]
  simp only [true_and, c0]
  split_ifs <;> omega

end CriticalFK.P1338
