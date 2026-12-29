import CriticalFK.P2047Goals

/-! P2047: **the balls of a hint are right.** One sample, one mark of the hint. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2047
open I01 P1856

theorem slice_mono {n : ℕ+} {M : ST1.Decorated n} (r : RingPanel M) {lo hi lo' hi' : ℕ} (h1 : lo' ≤ lo) (h2 : hi ≤ hi') : r.slice lo hi ⊆ r.slice lo' hi' :=
  biUnion_mono (fun _ ⟨i, h3, h4, h5⟩ => ⟨i, h1.trans h3, h4.trans_le h2, h5⟩) fun _ _ => subset_rfl

theorem run_mono {x : PalmSample} (p : MosaicPiece x) {lo hi lo' hi' : ℕ} (h1 : lo' ≤ lo) (h2 : hi ≤ hi') : run p lo hi ⊆ run p lo' hi' := by
  unfold run
  cases p.request with
  | sweep => rintro z ⟨y, e, h3, h4, h5⟩; exact ⟨y, e, h1.trans h3, h4.trans_le h2, h5⟩
  | chunk | central => exact slice_mono _ (by omega) (by omega)
  | face => exact slice_mono _ h1 h2
  | _ => exact subset_rfl

theorem drawn_mono (S : Scene) (k : ℕ) {lo hi lo' hi' : ℕ} (h1 : lo' ≤ lo) (h2 : hi ≤ hi') : drawn S k lo hi ⊆ drawn S k lo' hi' := by
  unfold drawn
  refine image_mono ?_
  cases S.piece k with
  | none => exact subset_rfl
  | some p => exact run_mono p h1 h2

theorem cut_unique {S : Scene} {k e m m' : ℕ} (h : CutBy S k e m) (h' : CutBy S k e m') : m = m' := by
  obtain ⟨D, r, h1, -⟩ := h
  obtain ⟨D', r', h2, -⟩ := h'
  have := Option.some.inj (h1.symm.trans h2)
  simp only [Prod.mk.injEq] at this
  exact this.2.2.2

theorem floor_lt {L : ℕ → ℕ} (hL : Tendsto L atTop atTop) {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) : ∀ᶠ j in atTop, ⌊x * L j⌋₊ < ⌊y * L j⌋₊ := by
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / (y - x))
  filter_upwards [hL.eventually_ge_atTop N] with j hj
  have h1 : 1 / (y - x) < L j := hN.trans_le (by exact_mod_cast hj)
  rw [div_lt_iff₀ (by linarith)] at h1
  have := Nat.floor_le (show 0 ≤ x * L j by positivity)
  exact Nat.lt_of_succ_le (Nat.le_floor (by push_cast; nlinarith))

theorem floor_mono {x y : ℝ} (L : ℕ) (h : x ≤ y) : ⌊x * L⌋₊ ≤ ⌊y * L⌋₊ := Nat.floor_le_floor (by gcongr)

theorem kind_of_place {ν r k n : ℕ} (hr : P2138.placeIn (P2138.kindsOf ν) n r = some k) : kindAt ν k n := by
  unfold P2138.placeIn at hr
  obtain ⟨⟨w, k'⟩, h1, h2⟩ := Option.map_eq_some_iff.1 hr
  obtain rfl : k' = k := h2
  obtain ⟨h3, h4⟩ := List.mem_filter.1 (List.mem_of_getElem? h1)
  have h5 := List.mem_zipIdx_iff_getElem?.1 h3
  have h4 : w.map Prod.fst = some n := by simpa using h4
  obtain ⟨⟨n', d⟩, rfl, h6⟩ := Option.map_eq_some_iff.1 h4
  obtain rfl : n' = n := h6
  exact ⟨d, h5⟩

section sample
variable {C : Case} {s : C.Ω × MosaicMarks}

/-- What is used of the sweeps at the sample. -/
abbrev SweepAt (C : Case) (s : C.Ω × MosaicMarks) (k : ℕ) : Prop :=
  Tendsto (fun j => count (C.scene j s) k) atTop atTop ∧
  (∀ a ∈ Icc (0:ℝ) 1, Both C s k a ∨ ∃ e m, Late (seen C s).1 e ∧ Jump C s k e a m) ∧
  ∀ e r, Late (seen C s).1 e → P2138.placeIn (P2138.kindsOf (seen C s).1) 1 r = some k → ∀ u, Before (seen C s) r e u → ∃ a m, Jump C s k e a m

/-- The mark is right for the cells of its part. -/
def Sound (C : Case) (s : C.Ω × MosaicMarks) (M k t : ℕ) (q : Mark) : Prop := ∀ᶠ j in atTop, ∀ l B, InPart M t (count (C.scene j s) k) l →
  Gives (C.scene j s) k l q B → drawn (C.scene j s) k l (l + 1) ⊆ Metric.closedBall (rationalCenter B) (3 / 2 * B.2.2)

theorem part_le {M t : ℕ} (ht : t < M) : ((t : ℚ) + 1) / M ≤ 1 := by
  rw [div_le_one (by exact_mod_cast (by omega : 0 < M))]; exact_mod_cast ht

/-- A mark without a jump. -/
theorem sound_plain (hM : Matched) {k κ M t : ℕ} (hk : kindAt (seen C s).1 k κ) (hκ : Long κ) (ht : t < M) {B : RationalBall} (hB : 0 < B.2.2)
    (h : P2046.Within ((seen C s).2.2 (k,(t : ℚ)/M,((t : ℚ)+1)/M)) B) : Sound C s M k t (B,none) := by
  have hB' : (0:ℝ) < B.2.2 := by exact_mod_cast hB
  filter_upwards [(hM C s k κ hk hκ _ _ B).1 h (B.2.2 / 2) (half_pos hB')] with j hj l B' ⟨h1, h2⟩ (h3 : B' = B)
  subst h3
  refine (drawn_mono _ _ h1 ?_).trans (hj.trans (Metric.closedBall_subset_closedBall (by linarith)))
  rw [min_eq_left (part_le ht)]; exact h2

/-- A mark with a jump. -/
theorem sound_jump (hM : Matched) (hF : Filled) (hfit : ∀ᶠ j in atTop, (C.scene j s).Fit) {k M t : ℕ} (hk : kindAt (seen C s).1 k 1) (ht : t < M)
    (hS : SweepAt C s k) {B B' : RationalBall} (hB : 0 < B.2.2) (hB' : 0 < B'.2.2) {u₀ u₁ : ℚ} {e : ℕ}
    (h : Marked (seen C s) M k t (B,some ((u₀,u₁),e,B'))) : Sound C s M k t (B,some ((u₀,u₁),e,B')) := by
  obtain ⟨hl, r, hr, h0, h1, ⟨v₀, g1, g2⟩, ⟨v₁, g3, g4⟩, H⟩ := h
  obtain ⟨hL, -, hc⟩ := hS
  obtain ⟨a, m, J⟩ := hc e r hl hr _ g4
  have T := J.time r hr
  have a0 : (u₀ : ℝ) < a := lt_of_lt_of_le (by exact_mod_cast g1) (not_lt.1 fun h => g2 ((T _).2 h))
  have a1 : a < u₁ := ((T _).1 g4).trans (by exact_mod_cast g3)
  have hBr : (0:ℝ) < B.2.2 := by exact_mod_cast hB
  have hBr' : (0:ℝ) < B'.2.2 := by exact_mod_cast hB'
  have ev (j) (hj : (C.scene j s).Fit) : kindAt (C.scene j s).data.1 k 1 := hk
  -- before the jump
  have left : ∀ᶠ j in atTop, ∀ l, ⌊(u₀ : ℝ) * count (C.scene j s) k⌋₊ ≤ l → l < m j →
      drawn (C.scene j s) k l (l + 1) ⊆ Metric.closedBall (rationalCenter B) (3 / 2 * B.2.2) := by
    obtain ⟨uS, b1, q, b2⟩ := J.left (B.2.2 / 8) (by positivity)
    obtain ⟨u₂, c1, c2⟩ := exists_rat_btwn (max_lt (max_lt b1 a0) J.inside.1)
    obtain ⟨u, c3, c4⟩ := exists_rat_btwn c2
    obtain ⟨u', c5, c6⟩ := exists_rat_btwn c4
    obtain ⟨c7, c8⟩ := max_lt_iff.1 c1
    obtain ⟨c7, c9⟩ := max_lt_iff.1 c7
    have w := (H u u' (by exact_mod_cast c9.trans c3) (by exact_mod_cast c5) (by exact_mod_cast c6.trans a1)).1
      fun h => absurd ((T _).1 h) (not_lt.2 c6.le)
    have hu1 : u < 1 := by exact_mod_cast c4.trans J.inside.2
    filter_upwards [b2, (hM C s k 1 hk (.inl rfl) _ _ B).1 w (B.2.2 / 8) (by positivity), floor_lt hL c8.le c3, hfit] with j d1 d2 d3 d4 l e1 e2 y hy
    unfold between at d2
    rw [min_eq_left hu1.le] at d2
    rw [Metric.mem_closedBall]
    rcases Nat.lt_or_ge l ⌊(u : ℝ) * count (C.scene j s) k⌋₊ with h3 | h3
    · have := Metric.mem_closedBall.1 (d2 (drawn_mono _ _ e1 h3 hy)); linarith
    · have hcount : ⌊(u₂ : ℝ) * count (C.scene j s) k⌋₊ < count (C.scene j s) k := by
        refine d3.trans_le ((floor_mono _ (show (u:ℝ) ≤ 1 by exact_mod_cast hu1.le)).trans ?_)
        rw [one_mul, Nat.floor_natCast]
      obtain ⟨y0, hy0⟩ := hF _ d4 k (ev j d4) _ _ (Nat.lt_succ_self _) hcount
      have f1 := Metric.mem_closedBall.1 (d2 (drawn_mono _ _ (floor_mono _ c9.le) d3 hy0))
      have f2 := d1 y0 (drawn_mono _ _ (floor_mono _ c7.le) (by omega) hy0)
      have f3 := d1 y (drawn_mono _ _ ((floor_mono _ (c7.trans c3).le).trans h3) e2 hy)
      have := dist_triangle4 y q y0 (rationalCenter B)
      rw [dist_comm q y0] at this
      linarith
  have right : ∀ᶠ j in atTop, ∀ l, l < ⌊((min u₁ 1 : ℚ) : ℝ) * count (C.scene j s) k⌋₊ → m j < l →
      drawn (C.scene j s) k l (l + 1) ⊆ Metric.closedBall (rationalCenter B') (3 / 2 * B'.2.2) := by
    obtain ⟨uS, b1, q, b2⟩ := J.right (B'.2.2 / 8) (by positivity)
    obtain ⟨u, c1, c2⟩ := exists_rat_btwn (lt_min (lt_min b1 a1) J.inside.2)
    obtain ⟨u', c3, c4⟩ := exists_rat_btwn c2
    obtain ⟨u₂, c5, c6⟩ := exists_rat_btwn c4
    obtain ⟨c7, c8⟩ := lt_min_iff.1 c6
    obtain ⟨c7, c9⟩ := lt_min_iff.1 c7
    have w := (H u u' (by exact_mod_cast a0.trans c1) (by exact_mod_cast c3) (by exact_mod_cast c5.trans c9)).2 ((T _).2 c1)
    have h0u : (0:ℝ) ≤ u' := (J.inside.1.trans (c1.trans c3)).le
    have k1 : (u₂ : ℝ) ≤ ((min u₁ 1 : ℚ) : ℝ) := by push_cast; exact le_min c9.le c8.le
    have k2 : (u₂ : ℝ) ≤ ((min uS 1 : ℚ) : ℝ) := by push_cast; exact le_min c7.le c8.le
    filter_upwards [b2, (hM C s k 1 hk (.inl rfl) _ _ B').1 w (B'.2.2 / 8) (by positivity), floor_lt hL h0u c5, hfit] with j d1 d2 d3 d4 l e1 e2 y hy
    unfold between at d2
    rw [Metric.mem_closedBall]
    rcases Nat.lt_or_ge l ⌊(u' : ℝ) * count (C.scene j s) k⌋₊ with h3 | h3
    · have hcount : ⌊(u' : ℝ) * count (C.scene j s) k⌋₊ < count (C.scene j s) k := by
        refine d3.trans_le ((floor_mono _ c8.le).trans ?_)
        rw [one_mul, Nat.floor_natCast]
      obtain ⟨y0, hy0⟩ := hF _ d4 k (ev j d4) _ _ (Nat.lt_succ_self _) hcount
      have f0 := d3.trans_le (floor_mono (count (C.scene j s) k) k2)
      have f1 := Metric.mem_closedBall.1 (d2 (drawn_mono _ _ le_rfl (d3.trans_le (floor_mono _ k1)) hy0))
      have f2 := d1 y0 (drawn_mono _ _ (by omega) f0 hy0)
      have f3 := d1 y (drawn_mono _ _ (by omega) (by omega) hy)
      have := dist_triangle4 y q y0 (rationalCenter B')
      rw [dist_comm q y0] at this
      linarith
    · have := Metric.mem_closedBall.1 (d2 (drawn_mono _ _ h3 e1 hy)); linarith
  filter_upwards [left, right, J.cut] with j d1 d2 d3 l B₁ ⟨e1, e2⟩ ⟨m', h3, h4⟩
  obtain rfl := cut_unique d3 h3
  rcases h4 with ⟨h4, rfl⟩ | ⟨h4, rfl⟩
  · exact d1 l ((floor_mono _ (by exact_mod_cast h0.le)).trans e1) h4
  · refine d2 l (e2.trans_le (floor_mono _ ?_)) h4
    exact_mod_cast le_min h1.le (part_le ht)

/-- **All marks of a hint which fits.** -/
theorem sound (hM : Matched) (hF : Filled) (hfit : ∀ᶠ j in atTop, (C.scene j s).Fit) (hS : ∀ k, kindAt (seen C s).1 k 1 → SweepAt C s k)
    {n : ℕ} {h : Hint} (H : Fits n h (seen C s)) : ∀ a ∈ h.2.2, Sound C s h.2.1 a.1.1 a.1.2 a.2 := by
  rintro ⟨⟨k, t⟩, B, o⟩ ha
  obtain ⟨ht, κ, d, hk, hκ⟩ := H.kind _ ha
  obtain ⟨hm, hb⟩ := H.good _ ha
  cases o with
  | none => exact sound_plain hM ⟨d, hk⟩ hκ ht (hb B (by simp [Mark.balls])).1 hm
  | some q =>
    obtain ⟨⟨u₀, u₁⟩, e, B'⟩ := q
    have hk1 : kindAt (seen C s).1 k 1 := kind_of_place (id hm).2.choose_spec.1
    exact sound_jump hM hF hfit hk1 ht (hS k hk1) (hb B (by simp [Mark.balls])).1 (hb B' (by simp [Mark.balls])).1 hm
end sample

end CriticalFK.P2047
