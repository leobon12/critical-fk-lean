import CriticalFK.P1343Chunk
import CriticalFK.P1681Count
import CriticalFK.P1374Follow

/-! P1343: the inner side of a ring slice which is retained from some size on has more and more slots. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical
namespace CriticalFK.P1343
open I01 S03 P872 P873 P865 P880

theorem floor_gap {N : ℝ} (hN : 0 ≤ N) (t u : ℝ) : N * (u - max t 0) - 1 ≤ (⌊N * u⌋₊ : ℝ) - ⌊N * t⌋₊ := by
  have h1 := Nat.lt_floor_add_one (N * u)
  have h2 : (⌊N * t⌋₊ : ℝ) ≤ N * max t 0 :=
    (Nat.cast_le.2 (Nat.floor_mono (mul_le_mul_of_nonneg_left (le_max_left t 0) hN))).trans
      (Nat.floor_le (mul_nonneg hN (le_max_right _ _)))
  linarith

theorem gap_pos {N : ℝ} (hN : 0 ≤ N) {t u : ℝ} (h : ⌊N * t⌋₊ < ⌊N * u⌋₊) : 0 < u - max t 0 := by
  by_contra hn
  have h1 : u ≤ max t 0 := by linarith
  have h2 : ⌊N * u⌋₊ ≤ ⌊N * max t 0⌋₊ := Nat.floor_mono (mul_le_mul_of_nonneg_left h1 hN)
  rcases max_cases t 0 with ⟨h3, -⟩ | ⟨h3, -⟩ <;> rw [h3] at h2
  · omega
  · rw [mul_zero, Nat.floor_zero] at h2; omega

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω}

theorem lin_large (h : Tendsto p.scale atTop atTop) {c : ℝ} (hc : 0 < c) (K : ℕ) :
    ∀ᶠ j in atTop, (K:ℝ) < c * p.scale j - 1 := by
  filter_upwards [(h.const_mul_atTop hc).eventually_gt_atTop ((K:ℝ) + 1)] with j hj
  linarith

/-- A ring of a caller. -/
theorem ring_grows (g : P1374.Base p ω) (hS : SliceBalance p ω) {q : MosaicRequests} {m : MosaicMarks} {i : ℕ}
    {r : MosaicRequest} (hr : isRing r = true)
    (hv : ∀ᶠ j in atTop, (readMosaicPiece (p.finite j ω) (p.scale j) q m i r).Valid (p.scale j) q m) (K : ℕ) :
    ∀ᶠ j in atTop, K < (chunkSlots (readMosaicPiece (p.finite j ω) (p.scale j) q m i r) false).length := by
  obtain ⟨a, v, -, hf⟩ := P1374.follow g r.address (hv.mono fun j h => by
    obtain ⟨c, -, -, -, -, -, hc, -⟩ := ring_data hr h
    exact ⟨c, hc⟩)
  obtain ⟨hκ, hd⟩ : 0 < cut r ∧ 0 < (P1481.ends m r).2 - max (P1481.ends m r).1 0 := by
    obtain ⟨j, hj⟩ := hv.exists
    obtain ⟨c, l, z, e, side, runs, -, -, -, -, -, -, -, h1, h2, h3, -, h4, -⟩ := ring_data hr hj
    rw [h1, h2] at h3
    exact ⟨h4, gap_pos (Nat.cast_nonneg _) h3⟩
  have hκ' : (0:ℝ) < cut r := by exact_mod_cast hκ
  generalize hD : (P1481.ends m r).2 - max (P1481.ends m r).1 0 = d at hd
  filter_upwards [hv, hf, g.ring a (cut r / 2) (by positivity), (hS (cut r * d / 4) (by positivity)).2 a,
    lin_large g.scale (show 0 < (cut r:ℝ) * d / 4 by positivity) K, g.scale.eventually_gt_atTop 0]
    with j h1 h2 h3 h4 h5 h6
  obtain ⟨c, l, z, e, side, runs, hc, hz, he, hs, -, -, hP, ho, hu, hlt, hle, -, hbig⟩ := ring_data hr h1
  have hmem : e ∈ requestTrace (p.finite j ω) a := P1374.trace_same h2 ▸ List.mem_of_getElem? he
  have b1 := abs_lt.1 (h3 e hmem side runs hs)
  have b2 := abs_lt.1 (h4 e hmem side runs hs _ _ hlt.le hle)
  obtain ⟨z', hz', hpe, -⟩ := step_data hc he
  cases Option.some.inj (hz.symm.trans hz')
  obtain ⟨-, f, f', H⟩ := face_tidy hpe hs
  have hF := event_face hpe hs
  have h7 := inner_length H hle hF.1 (lo := (readMosaicPiece (p.finite j ω) (p.scale j) q m i r).outerStart)
  have hf1 : ∃ f, FacePanelIdentification (p.finite j ω).2.1 z side runs e.child e.after.disk f := by
    obtain ⟨-, -, -, f, h1, h2, h3, -⟩ := hF
    exact ⟨f, h1, h2, h3⟩
  have e1 : P965.innerBefore (facePanel (p.finite j ω).2.1 z e) _ = _ := P1681.inner_face hs hf1 hle
  have e2 : P965.innerBefore (facePanel (p.finite j ω).2.1 z e) _ = _ := P1681.inner_face hs hf1 (hlt.le.trans hle)
  rw [e1, e2] at h7
  have e3 : (runs.take (readMosaicPiece (p.finite j ω) (p.scale j) q m i r).outerStop).sum =
      (runs.take (readMosaicPiece (p.finite j ω) (p.scale j) q m i r).outerStart).sum +
      ((runs.drop (readMosaicPiece (p.finite j ω) (p.scale j) q m i r).outerStart).take
        ((readMosaicPiece (p.finite j ω) (p.scale j) q m i r).outerStop -
          (readMosaicPiece (p.finite j ω) (p.scale j) q m i r).outerStart)).sum := by
    rw [← List.sum_append, ← List.take_add, Nat.add_sub_cancel' hlt.le]
  rw [e3, Nat.add_sub_cancel_left] at h7
  rw [chunkSlots_eq, hP]
  have h8 := floor_gap (Nat.cast_nonneg runs.length) (P1481.ends m r).1 (P1481.ends m r).2
  rw [hD, ← ho, ← hu] at h8
  have h9 : (cut r:ℝ) / 2 * p.scale j ≤ runs.length := by
    rw [Nat.cast_max] at hbig
    rcases lt_max_iff.1 hbig with h | h
    · nlinarith
    · linarith [b1.1]
  have h10 : (cut r:ℝ) / 2 * p.scale j * d ≤ runs.length * d := mul_le_mul_of_nonneg_right h9 hd.le
  have h11 : ((_ : ℕ) : ℝ) ≤ _ := Nat.cast_le.2 h7
  have h12 : (K:ℝ) < ((slots (facePanel (p.finite j ω).2.1 z e) (readMosaicPiece (p.finite j ω) (p.scale j) q m i r).outerStart
      (readMosaicPiece (p.finite j ω) (p.scale j) q m i r).outerStop false).length : ℝ) := by
    refine lt_of_lt_of_le ?_ h11
    linarith [b2.1]
  exact_mod_cast h12

/-- The central ring. -/
theorem central_grows (g : P1374.Base p ω) (hS : SliceBalance p ω)
    (hcut : ∀ j, (∃ pair, embeddedCut (markedLoop (p.finite j ω)) = some pair) ∧ 0 < palmBlue (p.finite j ω))
    {q : MosaicRequests} {m : MosaicMarks} {i : ℕ} {t u : MosaicTime}
    (hv : ∀ᶠ j in atTop, (readMosaicPiece (p.finite j ω) (p.scale j) q m i (.central t u)).Valid (p.scale j) q m) (K : ℕ) :
    ∀ᶠ j in atTop, K < (chunkSlots (readMosaicPiece (p.finite j ω) (p.scale j) q m i (.central t u)) false).length := by
  have hd : 0 < mosaicTime m u - max (mosaicTime m t) 0 := by
    obtain ⟨j, hj⟩ := hv.exists
    obtain ⟨-, h1, h2, h3, -⟩ := central_data hj
    rw [h1, h2] at h3
    exact gap_pos (Nat.cast_nonneg _) h3
  generalize hD : mosaicTime m u - max (mosaicTime m t) 0 = d at hd
  have hL := g.len
  generalize hLL : (p.limit ω).perimeter [] = L at hL
  have hb := g.blue
  rw [hLL] at hb
  filter_upwards [hv, (hS (L * d / 8) (by positivity)).1, hb.eventually (lt_mem_nhds (show L / 2 < L by linarith)),
    lin_large g.scale (show 0 < L * d / 4 by positivity) K, g.scale.eventually_gt_atTop 0] with j h1 h2 h3 h4 h5
  obtain ⟨hP, ho, hu, hlt, hle⟩ := central_data h1
  obtain ⟨⟨pair, hpair⟩, hk⟩ := hcut j
  obtain ⟨-, ⟨f, f', H⟩, -⟩ := central_tidy hpair
  have h7 := inner_length H hle hk (lo := (readMosaicPiece (p.finite j ω) (p.scale j) q m i (.central t u)).outerStart)
  rw [chunkSlots_eq, hP]
  have h8 := floor_gap (Nat.cast_nonneg (palmBlue (p.finite j ω))) (mosaicTime m t) (mosaicTime m u)
  rw [hD, ← ho, ← hu] at h8
  generalize (readMosaicPiece (p.finite j ω) (p.scale j) q m i (.central t u)).outerStart = lo at *
  generalize (readMosaicPiece (p.finite j ω) (p.scale j) q m i (.central t u)).outerStop = hi at *
  have a1 := abs_lt.1 (h2 0 hi (Nat.zero_le _) hle)
  have a2 := abs_lt.1 (h2 0 lo (Nat.zero_le _) (hlt.le.trans hle))
  have c1 := P1681.inner_central hpair hle
  have c2 := P1681.inner_central hpair (hlt.le.trans hle)
  rw [c1] at a1
  rw [c2] at a2
  push_cast at a1 a2
  have h9 : L / 2 * p.scale j ≤ palmBlue (p.finite j ω) := ((lt_div_iff₀ h5).1 h3).le
  have h10 := mul_le_mul_of_nonneg_right h9 hd.le
  have h7' := Nat.sub_le_iff_le_add.1 h7
  have h11 : (P965.innerBefore (centralPanel (p.finite j ω)) hi : ℝ) ≤
      ((slots (centralPanel (p.finite j ω)) lo hi false).length : ℝ) + P965.innerBefore (centralPanel (p.finite j ω)) lo := by
    exact_mod_cast h7'
  have h12 : (K:ℝ) < ((slots (centralPanel (p.finite j ω)) lo hi false).length : ℝ) := by
    linarith [a1.1, a2.2]
  exact_mod_cast h12

theorem chunk_grows (g : P1374.Base p ω) (hS : SliceBalance p ω)
    (hcut : ∀ j, (∃ pair, embeddedCut (markedLoop (p.finite j ω)) = some pair) ∧ 0 < palmBlue (p.finite j ω))
    {q : MosaicRequests} {m : MosaicMarks} {i : ℕ} {r : MosaicRequest} (hr : r.isChunk = true)
    (hv : ∀ᶠ j in atTop, (readMosaicPiece (p.finite j ω) (p.scale j) q m i r).Valid (p.scale j) q m) (K : ℕ) :
    ∀ᶠ j in atTop, K < (chunkSlots (readMosaicPiece (p.finite j ω) (p.scale j) q m i r) false).length := by
  rcases isChunk_cases hr with h | ⟨t, u, rfl⟩
  · exact ring_grows g hS h hv K
  · exact central_grows g hS hcut hv K

end CriticalFK.P1343
