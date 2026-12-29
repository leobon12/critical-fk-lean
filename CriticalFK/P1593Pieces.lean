import CriticalFK.P1593Near

/-! P1593: the states at the two ends of every piece, the outer lengths of the ring slices and the durations of the
sweeps are of the order of their units. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1593
open I01 S08 P1153 P1374 P1644 P965

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {m : MosaicMarks} {h : ℕ}

/-- The time at which the state before a piece is read. -/
def startTime (n : ℕ) : MosaicRequest → MosaicTime
  | .sweep _ t _ => t
  | .terminal _ t => t
  | .bridge _ _ | .face _ _ | .chunk _ _ _ _ => .beforeJump n
  | .fresh _ | .central _ _ => .start

theorem jump_asks {r : MosaicRequest} (hj : r.isJump = true) : ∃ ε f, P1311.asks r = some (r.address, ε, f) := by
  cases r <;> simp [MosaicRequest.isJump] at hj <;> simp [P1311.asks, MosaicRequest.address]

theorem piece_before {x : PalmSample} {P : ℝ} {q : MosaicRequests} {n : ℕ} {r}
    (hr : q[n]? = some r) (hv : (readMosaicPiece x P q m n r).Valid P q m) :
    (readMosaicPiece x P q m n r).before = mosaicState x r.address (requestStep x P q m r.address (startTime n r)) := by
  have key : r.isJump = true → startTime n r = .beforeJump n → (readMosaicPiece x P q m n r).before =
      mosaicState x r.address (requestStep x P q m r.address (startTime n r)) := fun hj hs => by
    obtain ⟨ε, f, ha⟩ := jump_asks hj
    obtain ⟨i, e, -, h2, -, -, -, -, -, -, h3⟩ := jump_read hr ha hv
    rw [h3, hs]
    simp [requestStep, h2]
  cases r with
  | fresh a => rfl
  | central t u => rfl
  | sweep a t u => rfl
  | terminal a t => rfl
  | bridge a ε => exact key rfl rfl
  | face a ε => exact key rfl rfl
  | chunk a ε t u => exact key rfl rfl

theorem start_cut {n : ℕ} {r} (hr : (mosaicRequests h)[n]? = some r) : IsCut h r.address (startTime n r) := by
  have hm := List.mem_of_getElem? hr
  cases r with
  | fresh a => exact .start
  | central t u => exact .start
  | sweep a t u => exact .sweep_first hm
  | terminal a t => exact .stop hm
  | bridge a ε => exact .before hr rfl rfl
  | face a ε => exact .before hr rfl rfl
  | chunk a ε t u => exact .before hr rfl rfl

theorem stop_cut {n : ℕ} {r} (hr : (mosaicRequests h)[n]? = some r) : IsCut h r.address (P1457.stopTime n r) := by
  have hm := List.mem_of_getElem? hr
  cases r with
  | fresh a => exact .start
  | central t u => exact .start
  | sweep a t u => exact .sweep_last hm
  | terminal a t => exact .stop hm
  | bridge a ε => exact .after hr rfl rfl
  | face a ε => exact .after hr rfl rfl
  | chunk a ε t u => exact .after hr rfl rfl

/-- The caller of every request is there. -/
theorem piece_caller (S : Site p ω m h) {n : ℕ} {r} (hr : (mosaicRequests h)[n]? = some r) :
    ∀ᶠ j in atTop, ∃ c, mosaicCaller (p.finite j ω) r.address = some c :=
  (S.legal.at hr).mono fun _ hj => P1311.state_caller ((P1457.piece_after hr hj).2 ▸ hj.2.2.1)

/-- **All sizes of one piece.** -/
theorem piece_held (S : Site p ω m h) {n : ℕ} {r} (hr : (mosaicRequests h)[n]? = some r) :
    Held p.scale fun j x => ∃ k ∈ P1302.pieceSizes (readMosaicPiece (p.finite j ω) (p.scale j) (mosaicRequests h) m n r), x = (k : ℕ) := by
  have hP := S.good.scale
  have hc := piece_caller S hr
  have H := (cut_held S hc (start_cut hr)).or hP (cut_held S hc (stop_cut hr))
  by_cases hj : r.isJump = true
  · obtain ⟨ε, f, ha⟩ := jump_asks hj
    refine (H.or hP (jump_held S hr ha)).sub ?_
    filter_upwards [S.legal.at hr] with j hv x ⟨k, hk, hx⟩
    subst hx
    obtain ⟨i, e, h1, -, -, -, -, -, -, h2, -⟩ := jump_read hr ha hv
    simp only [P1302.pieceSizes, P562.readMosaicPiece_request, hj, ite_true, List.mem_append, List.mem_map, Option.mem_toList,
      h2, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_cons] at hk
    rcases hk with ⟨z, hz | hz, rfl⟩ | rfl | hk
    · exact .inl (.inl ⟨z, (piece_before hr hv).symm.trans hz, rfl⟩)
    · exact .inl (.inr ⟨z, (P1457.piece_after hr hv).2.symm.trans hz, rfl⟩)
    · exact .inr ⟨i, e, h1, .inl rfl⟩
    · cases hs : e.step with
      | bridge s k' => rw [hs] at hk; simp at hk
      | face s runs =>
        rw [hs] at hk
        simp only [List.mem_singleton] at hk
        exact .inr ⟨i, e, h1, .inr ⟨s, runs, hs, by rw [hk]⟩⟩
  · refine H.sub ?_
    filter_upwards [S.legal.at hr] with j hv x ⟨k, hk, hx⟩
    subst hx
    simp only [P1302.pieceSizes, P562.readMosaicPiece_request, hj, List.mem_append, List.mem_map, Option.mem_toList,
      Bool.false_eq_true, ite_false, List.not_mem_nil, or_false] at hk
    obtain ⟨z, hz | hz, rfl⟩ := hk
    · exact .inl ⟨z, (piece_before hr hv).symm.trans hz, rfl⟩
    · exact .inr ⟨z, (P1457.piece_after hr hv).2.symm.trans hz, rfl⟩

/-! ## Outer lengths -/

/-- A slice of a long ring between two different ratios. -/
theorem slice_low {P : ℕ → ℝ} (hP : Tendsto P atTop atTop) {N : ℕ → ℕ} {κ s t : ℝ} (hκ : 0 < κ) (hs : 0 ≤ s) (hst : s < t)
    (hN : ∀ᶠ j in atTop, κ * P j ≤ N j) : ∀ᶠ j in atTop, κ * (t - s) / 2 ≤ ((⌊(N j : ℝ) * t⌋₊ - ⌊(N j : ℝ) * s⌋₊ : ℕ) : ℝ) / P j := by
  have hd : 0 < κ * (t - s) / 2 := by have := sub_pos.2 hst; positivity
  filter_upwards [hN, hP.eventually_gt_atTop 0, hP.eventually_gt_atTop (1 / (κ * (t - s) / 2))] with j h1 h2 h3
  rw [le_div_iff₀ h2]
  have h4 : 1 < κ * (t - s) / 2 * P j := by rw [div_lt_iff₀ hd] at h3; linarith
  have h5 := Nat.lt_floor_add_one ((N j : ℝ) * t)
  have h6 := Nat.floor_le (show 0 ≤ (N j : ℝ) * s by positivity)
  have h7 : κ * P j * (t - s) ≤ N j * (t - s) := mul_le_mul_of_nonneg_right h1 (sub_pos.2 hst).le
  have h8 : (⌊(N j : ℝ) * t⌋₊ : ℝ) ≤ ((⌊(N j : ℝ) * t⌋₊ - ⌊(N j : ℝ) * s⌋₊ : ℕ) : ℝ) + ⌊(N j : ℝ) * s⌋₊ := by
    exact_mod_cast (show _ ≤ _ - _ + _ by omega)
  nlinarith

theorem ratio_lt {N : ℕ} {s t : ℝ} (h : ⌊(N : ℝ) * s⌋₊ < ⌊(N : ℝ) * t⌋₊) : s < t := by
  by_contra hn
  exact absurd (Nat.floor_le_floor (mul_le_mul_of_nonneg_left (not_lt.1 hn) (Nat.cast_nonneg N))) (not_le.2 h)

/-- **Outer length of a slice.** -/
theorem outer_held (S : Site p ω m h) {n : ℕ} {r} (hr : (mosaicRequests h)[n]? = some r) (hc : r.isChunk = true) :
    Held p.scale fun j x => x = ((readMosaicPiece (p.finite j ω) (p.scale j) (mosaicRequests h) m n r).outerCount : ℕ) := by
  have hP := S.good.scale
  obtain ⟨⟨y, hy⟩, -⟩ := P1311.chunk_limit S.good S.legal hr hc
  suffices low : ∃ κ : ℝ, 0 < κ ∧ ∀ᶠ j in atTop,
      κ ≤ ((readMosaicPiece (p.finite j ω) (p.scale j) (mosaicRequests h) m n r).outerCount : ℝ) / p.scale j by
    obtain ⟨κ, k1, k2⟩ := low
    exact held_lim hP (k1.trans_le (ge_of_tendsto hy k2)) hy (.of_forall fun j x hx => by rw [hx]; exact ⟨le_rfl, by linarith⟩)
  have hV := S.legal.at hr
  -- the ring of a jump
  have ring : ∀ {b ε}, P1311.asks r = some (b, ε, true) → ∃ κ : ℝ, 0 < κ ∧ ∀ᶠ j in atTop, ∃ i e side runs,
      mosaicJump (p.finite j ω) b (p.scale j) ε true (m.2[n]?.getD 0) = some (i, e) ∧ e.step = .face side runs ∧
        κ * p.scale j ≤ runs.length := fun {b ε} ha => by
    obtain ⟨K, k1, k2⟩ := jump_held S hr ha
    refine ⟨1 / K, by positivity, ?_⟩
    filter_upwards [k2, hV] with j h1 h2
    obtain ⟨i, e, q1, -, -, -, q2, -⟩ := jump_read hr ha h2
    cases hs : e.step with
    | bridge s k => rw [hs] at q2; simp [isFace] at q2
    | face s runs =>
      refine ⟨i, e, s, runs, q1, hs, ?_⟩
      have := (h1 _ ⟨i, e, q1, .inr ⟨s, runs, hs, rfl⟩⟩).1
      rwa [one_div_mul_eq_div]
  cases r with
  | fresh | sweep | bridge | terminal => simp [MosaicRequest.isChunk] at hc
  | central t u =>
    obtain ⟨j, hj⟩ := hV.exists
    obtain ⟨-, -, -, -, -, -, -, h0, -, h2, -⟩ := hj
    have hlt : mosaicTime m t < mosaicTime m u := ratio_lt h2
    have hL := S.good.len
    refine ⟨(p.limit ω).perimeter [] / 2 * (mosaicTime m u - mosaicTime m t) / 2, by have := sub_pos.2 hlt; positivity, ?_⟩
    refine slice_low hP (half_pos hL) h0 hlt ?_
    filter_upwards [S.good.blue.eventually_const_lt (half_lt_self hL), hP.eventually_gt_atTop 0] with j h3 h4
    exact ((lt_div_iff₀ h4).1 h3).le
  | face b ε =>
    obtain ⟨κ, k1, k2⟩ := ring rfl
    refine ⟨κ, k1, ?_⟩
    filter_upwards [k2, hP.eventually_gt_atTop 0] with j ⟨i, e, s, runs, q1, q2, q3⟩ hj
    rw [le_div_iff₀ hj]
    simpa [readMosaicPiece, MosaicRequest.address, q1, q2, MosaicPiece.outerCount] using q3
  | chunk b ε t u =>
    obtain ⟨κ, k1, k2⟩ := ring rfl
    let N : ℕ → ℕ := fun j => ((mosaicJump (p.finite j ω) b (p.scale j) ε true (m.2[n]?.getD 0)).map
      fun e => (P1311.runsOf e.2.step).length).getD 0
    have hN : ∀ᶠ j in atTop, κ * p.scale j ≤ N j ∧
        (readMosaicPiece (p.finite j ω) (p.scale j) (mosaicRequests h) m n (.chunk b ε t u)).outerStart = ⌊(N j : ℝ) * mosaicTime m t⌋₊ ∧
        (readMosaicPiece (p.finite j ω) (p.scale j) (mosaicRequests h) m n (.chunk b ε t u)).outerStop = ⌊(N j : ℝ) * mosaicTime m u⌋₊ := by
      filter_upwards [k2] with j ⟨i, e, s, runs, q1, q2, q3⟩
      have : N j = runs.length := by simp [N, q1, q2, P1311.runsOf]
      rw [this]
      exact ⟨q3, by simp [readMosaicPiece, MosaicRequest.address, q1, q2], by simp [readMosaicPiece, MosaicRequest.address, q1, q2]⟩
    obtain ⟨j, hj, -, e1, e2⟩ := (hV.and hN).exists
    replace hj := hj.2.2.2
    rw [P562.readMosaicPiece_request] at hj
    obtain ⟨-, -, -, -, -, h0, -, h2, -⟩ := hj
    rw [e1, e2] at h2
    have hlt : mosaicTime m t < mosaicTime m u := ratio_lt h2
    refine ⟨κ * (mosaicTime m u - mosaicTime m t) / 2, by have := sub_pos.2 hlt; positivity, ?_⟩
    filter_upwards [slice_low hP k1 h0 hlt (hN.mono fun j hj => hj.1), hN] with j h3 ⟨_, h4, h5⟩
    rw [MosaicPiece.outerCount, h4, h5]; exact h3

/-! ## Durations -/

/-- A sweep does not stand over a designated jump of its caller. -/
theorem sweep_apart {x : PalmSample} {q r : MosaicPiece x} {b t u} (hq : q.request = .sweep b t u) (hr : r.request.isJump = true)
    (ha : r.request.address = b) (hs : q.Separate r ∨ r.Separate q) : q.last ≤ r.first ∨ r.last ≤ q.first := by
  unfold MosaicPiece.Separate at hs
  rw [hq] at hs
  cases h : r.request <;> rw [h] at hs hr ha <;> simp [MosaicRequest.isJump, MosaicRequest.address] at hs hr ha
  all_goals
    subst ha
    simp only [forall_const] at hs
    tauto

/-- **Duration of a sweep.** -/
theorem sweep_held (S : Site p ω m h) (hsep : ∃ᶠ j in atTop, (finiteMosaicPieces (p.finite j ω) (p.scale j) h m).Pairwise MosaicPiece.Separate)
    {n : ℕ} {b t u} (hr : (mosaicRequests h)[n]? = some (.sweep b t u)) :
    Held (T p) fun j x => x = (((readMosaicPiece (p.finite j ω) (p.scale j) (mosaicRequests h) m n (.sweep b t u)).last -
      (readMosaicPiece (p.finite j ω) (p.scale j) (mosaicRequests h) m n (.sweep b t u)).first : ℕ) : ℝ) := by
  have g := S.set.ready.base
  have hT := T_atTop (p := p) g.scale
  have hm := List.mem_of_getElem? hr
  have hc : ∀ᶠ j in atTop, ∃ c, mosaicCaller (p.finite j ω) b = some c := piece_caller S hr
  obtain ⟨a, v, hv, hf⟩ := P1374.follow g b hc
  obtain ⟨f, s, C, e⟩ := cut_all S.set hv hf hc S.legal (.sweep_first hm)
  obtain ⟨f', s', C', e'⟩ := cut_all S.set hv hf hc S.legal (.sweep_last hm)
  have hV := S.legal.at hr
  have hlt : ∀ᶠ j in atTop, f j < f' j := by
    filter_upwards [hV, e, e'] with j h1 h2 h3
    have h4 : (readMosaicPiece (p.finite j ω) (p.scale j) (mosaicRequests h) m n (.sweep b t u)).first <
      (readMosaicPiece (p.finite j ω) (p.scale j) (mosaicRequests h) m n (.sweep b t u)).last := h1.2.2.2.2.2.1
    rw [← h2.1, ← h3.1]; exact h4
  have l := C.fin.tendsto g hv
  have l' := C'.fin.tendsto g hv
  have hle : (s : ℝ) ≤ s' := le_of_tendsto_of_tendsto l l' (by
    filter_upwards [hlt, hT.eventually_gt_atTop 0] with j h1 h2
    exact div_le_div_of_nonneg_right (by exact_mod_cast h1.le) h2.le)
  have hne : s ≠ s' := by
    rintro rfl
    by_cases h0 : G (path v) s = 0
    · obtain ⟨j, hj⟩ := hlt.exists
      exact absurd (C.same_flat C' h0 j) hj.ne
    obtain ⟨I, hI⟩ := jump_at g hv C.lt h0
    have hfI : (∀ᶠ j in atTop, f j = I j) ∧ ∀ᶠ j in atTop, f' j = I j + 1 := by
      rcases C.at_jump g hv h0 hI with h1 | h1 <;> rcases C'.at_jump g hv h0 hI with h2 | h2
      · obtain ⟨j, q1, q2, q3⟩ := (hlt.and (h1.and h2)).exists; omega
      · exact ⟨h1, h2⟩
      · obtain ⟨j, q1, q2, q3⟩ := (hlt.and (h1.and h2)).exists; omega
      · obtain ⟨j, q1, q2, q3⟩ := (hlt.and (h1.and h2)).exists; omega
    obtain ⟨hfI, hfI'⟩ := hfI
    have hval : ∀ᶠ j in atTop, ValidTime (p.finite j ω) (p.scale j) (mosaicRequests h) m b t := hV.mono fun j hj => hj.2.2.2.1
    have hq : P1374.Positive (mosaicRequests h) := S.legal.positive
    cases t with
    | stop => obtain ⟨j, hj⟩ := hval.exists; exact hj.2.1 rfl
    | start =>
      have : (s : ℝ) = 0 := tendsto_nhds_unique l (tendsto_const_nhds.congr' (e.mono fun j hj => by
        change (0:ℝ) = (f j : ℝ) / T p j
        rw [← hj.1]; simp [requestStep]))
      exact h0 (by rw [NNReal.coe_eq_zero.1 this]; exact G_zero _)
    | mark lo hi k =>
      obtain ⟨j, hj⟩ := hval.exists
      obtain ⟨b1, b2, b3, -⟩ := hj.1
      have h6 := floor_time g (mosaicTime m (.mark lo hi k)).toNNReal
      rw [Real.coe_toNNReal _ (b1.trans b3.le)] at h6
      have e0 : (s : ℝ) = mosaicTime m (.mark lo hi k) := tendsto_nhds_unique l (h6.congr' (e.mono fun j hj => by
        change _ = (f j : ℝ) / T p j
        rw [← hj.1]; rfl))
      have h7 := (S.set.ready.quiet lo hi k b2 a v hv).1
      rw [← e0, Real.toNNReal_coe] at h7
      exact h0 h7
    | afterJump i =>
      obtain ⟨I', τ, -, r1, r2, r3⟩ := P1374.designated_limit g hv hf hq (i := i) (hval.mono fun j hj => hj.2.2 i (.inr rfl))
      have h8 : ∀ᶠ j in atTop, f j = I' j + 1 := by
        filter_upwards [e, r3] with j q1 q2
        rw [← q1.1]; simp [requestStep, q2]
      have r4 := (at_tendsto g hv r2).add ((tendsto_const_nhds (x := (1:ℝ))).div_atTop hT)
      rw [add_zero] at r4
      have r5 := tendsto_nhds_unique l (r4.congr' (h8.mono fun j hj => by simp only [hj, Nat.cast_add, Nat.cast_one, add_div]))
      have r6 : s = τ := NNReal.coe_injective r5
      subst r6
      obtain ⟨j, q1, q2, q3⟩ := (hfI.and (h8.and (hI.same g hv r2))).exists
      omega
    | beforeJump i =>
      obtain ⟨j, q0, q1, q2, q3, q4, q5, q6⟩ := (hsep.and_eventually (hfI.and (hfI'.and (e.and (e'.and (hval.and S.legal)))))).exists
      obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 (q5.2.2 i (.inl rfl))
      obtain ⟨r, w1, w2, w3⟩ := P1645.designated_request (by rw [hk]; rfl)
      obtain ⟨ε, F, ha⟩ := jump_asks w3
      obtain ⟨k', _, -, w4, -, -, -, w5, w6, -⟩ := jump_read w1 ha (q6 _ (P1311.piece_mem w1))
      rw [w2, hk] at w4
      cases w4
      have w7 : k = f j := by rw [← q3.1]; simp [requestStep, hk]
      have hni : n ≠ i := by
        rintro rfl
        rw [hr] at w1; cases w1; simp [MosaicRequest.isJump] at w3
      have g1 := P1179.pieces_get (x := p.finite j ω) (P := p.scale j) (m := m) hr
      have g2 := P1179.pieces_get (x := p.finite j ω) (P := p.scale j) (m := m) w1
      obtain ⟨l1, g1⟩ := List.getElem?_eq_some_iff.1 g1
      obtain ⟨l2, g2⟩ := List.getElem?_eq_some_iff.1 g2
      have hs := List.pairwise_iff_getElem.1 q0
      have hs' : MosaicPiece.Separate (readMosaicPiece (p.finite j ω) (p.scale j) (mosaicRequests h) m n (.sweep b (.beforeJump i) u))
          (readMosaicPiece (p.finite j ω) (p.scale j) (mosaicRequests h) m i r) ∨
          MosaicPiece.Separate (readMosaicPiece (p.finite j ω) (p.scale j) (mosaicRequests h) m i r)
          (readMosaicPiece (p.finite j ω) (p.scale j) (mosaicRequests h) m n (.sweep b (.beforeJump i) u)) := by
        rcases lt_or_gt_of_ne hni with hh | hh
        · left; have := hs n i l1 l2 hh; rwa [g1, g2] at this
        · right; have := hs i n l2 l1 hh; rwa [g1, g2] at this
      have w8 := sweep_apart (t := .beforeJump i) (u := u) (b := b) (P562.readMosaicPiece_request ..)
        (by rw [P562.readMosaicPiece_request]; exact w3) (by rw [P562.readMosaicPiece_request]; exact w2) hs'
      have w9 : (readMosaicPiece (p.finite j ω) (p.scale j) (mosaicRequests h) m n (.sweep b (.beforeJump i) u)).first = f j := q3.1
      have w10 : (readMosaicPiece (p.finite j ω) (p.scale j) (mosaicRequests h) m n (.sweep b (.beforeJump i) u)).last = f' j := q4.1
      rw [w9, w10, w5, w6] at w8
      omega
  have hpos : (0:ℝ) < s' - s := sub_pos.2 (lt_of_le_of_ne hle fun h => hne (NNReal.coe_injective h))
  refine held_lim hT (f := fun j => (f' j : ℝ) - f j) hpos ((l'.sub l).congr fun j => (sub_div _ _ _).symm) ?_
  filter_upwards [e, e', hlt] with j h1 h2 h3 x hx
  have h4 : x = ((f' j - f j : ℕ) : ℝ) := by rw [hx, ← h1.1, ← h2.1]; rfl
  rw [h4, Nat.cast_sub h3.le]
  exact ⟨le_rfl, by linarith⟩

end CriticalFK.P1593
