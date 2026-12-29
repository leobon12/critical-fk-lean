import CriticalFK.P1866Ends

/-! P1866: **the shape of a part of a sweep, a terminal or a bridge at one good sample**: the finite reading converges, and its limit is
the shape of the part. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1866
open S08 I01 P1153 P1374 P1160 P1823

/-! ## The part of a sweep -/

section Part
variable {x : PalmSample}

/-- Points of a part of a sweep. -/
theorem mem_part {p : MosaicPiece x} {n t u} (hp : p.request = .sweep n t u) (s w : ℚ) (z) : z ∈ p.part s w ↔
    ∃ y e, ⌊(s : ℝ) * p.events.length⌋₊ ≤ y ∧ y < ⌊(w : ℝ) * p.events.length⌋₊ ∧ p.events[y]? = some e ∧
      (z ∈ e.child.cell ∨ ∃ b, p.eventBefore y = some b ∧ z ∈ exposedOperation x.2.1 b e) := by
  obtain ⟨q, first, last, before, after, events, o1, o2⟩ := p
  obtain rfl : q = .sweep n t u := hp
  set lo := ⌊(s : ℝ) * events.length⌋₊ with hlo
  set hi := ⌊(w : ℝ) * events.length⌋₊ with hhi
  let p : MosaicPiece x := ⟨.sweep n t u, first, last, before, after, events, o1, o2⟩
  let p' : MosaicPiece x := ⟨.sweep n t u, first, last, p.eventBefore lo, after, (events.drop lo).take (hi - lo), o1, o2⟩
  have hget : ∀ i, i < hi - lo → p'.events[i]? = events[lo + i]? := fun i hi' => by
    change ((events.drop lo).take (hi - lo))[i]? = _
    rw [List.getElem?_take, ite_eq_left hi', List.getElem?_drop]
  have hbe : ∀ i, i < hi - lo → p'.eventBefore i = p.eventBefore (lo + i) := fun i hi' => by
    rcases Nat.eq_zero_or_pos i with rfl | h0
    · rfl
    · change (if i = 0 then _ else (p'.events[i-1]?).map _) = if lo + i = 0 then _ else (events[lo + i - 1]?).map _
      rw [ite_eq_right h0.ne', ite_eq_right (by omega), hget _ (by omega), show lo + i - 1 = lo + (i - 1) by omega]
  change z ∈ ⋃ i : Fin p'.events.length, p'.events[i].child.cell ∪
    ((p'.eventBefore i).map (fun b => exposedOperation x.2.1 b p'.events[i])).getD ∅ ↔
    ∃ y e, lo ≤ y ∧ y < hi ∧ events[y]? = some e ∧ (z ∈ e.child.cell ∨ ∃ b, p.eventBefore y = some b ∧ z ∈ exposedOperation x.2.1 b e)
  rw [mem_iUnion]
  constructor
  · rintro ⟨⟨i, hi'⟩, hz⟩
    have h1 : i < hi - lo := by
      have h2 : i < ((events.drop lo).take (hi - lo)).length := hi'
      exact h2.trans_le (List.length_take_le _ _)
    refine ⟨lo + i, p'.events[i], by omega, by omega, by rw [← hget i h1]; exact List.getElem?_eq_getElem hi', hz.imp id fun hz => ?_⟩
    change z ∈ ((p'.eventBefore i).map (fun b => exposedOperation x.2.1 b p'.events[i])).getD ∅ at hz
    rw [← hbe i h1]
    cases hb : p'.eventBefore i with
    | none => simp [hb] at hz
    | some b => exact ⟨b, rfl, by simpa [hb] using hz⟩
  · rintro ⟨y, e, h1, h2, he, hz⟩
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le h1
    have h3 : i < hi - lo := by omega
    obtain ⟨h4, h5⟩ := List.getElem?_eq_some_iff.1 ((hget i h3).trans he)
    refine ⟨⟨i, h4⟩, ?_⟩
    change z ∈ (p'.events[i]).child.cell ∪ ((p'.eventBefore i).map (fun b => exposedOperation x.2.1 b (p'.events[i]))).getD ∅
    rw [h5, hbe i h3]
    refine hz.imp id ?_
    rintro ⟨b, hb, hz⟩
    simpa [hb] using hz

/-- The part of a sweep is empty if the fractions leave nothing of [0,1]. -/
theorem part_empty {p : MosaicPiece x} {n t u} (hp : p.request = .sweep n t u) {s w : ℚ} (h : ¬ max s 0 < min w 1) : p.part s w = ∅ := by
  refine eq_empty_of_forall_notMem fun z hz => ?_
  obtain ⟨y, e, h1, h2, h3, -⟩ := (mem_part hp s w z).1 hz
  obtain ⟨h4, -⟩ := List.getElem?_eq_some_iff.1 h3
  refine h ?_
  have hw : (0:ℚ) < w := by
    by_contra h0
    rw [Nat.floor_of_nonpos (mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast not_lt.1 h0) (Nat.cast_nonneg _))] at h2
    omega
  have hs : s < 1 := by
    by_contra h0
    have h5 : (1:ℝ) ≤ s := by exact_mod_cast not_lt.1 h0
    have h6 : p.events.length ≤ ⌊(s : ℝ) * p.events.length⌋₊ := Nat.le_floor (le_mul_of_one_le_left (Nat.cast_nonneg _) h5)
    omega
  have hsw : s < w := by
    by_contra h0
    have h5 : (w:ℝ) ≤ s := by exact_mod_cast not_lt.1 h0
    have h6 : ⌊(w : ℝ) * p.events.length⌋₊ ≤ ⌊(s : ℝ) * p.events.length⌋₊ :=
      Nat.floor_le_floor (mul_le_mul_of_nonneg_right h5 (Nat.cast_nonneg _))
    omega
  simp [hw, hs, hsw]

theorem floor_low (s : ℚ) (N : ℕ) : ⌊((max s 0 : ℚ) : ℝ) * N⌋₊ = ⌊(s : ℝ) * N⌋₊ := by
  rcases le_total s 0 with h | h
  · rw [max_eq_right h, Nat.floor_of_nonpos (a := (s : ℝ) * N) (mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast h) (Nat.cast_nonneg _))]
    simp
  · rw [max_eq_left h]

theorem floor_high (w : ℚ) (N y : ℕ) (hy : y < N) : y < ⌊((min w 1 : ℚ) : ℝ) * N⌋₊ ↔ y < ⌊(w : ℝ) * N⌋₊ := by
  rcases le_total w 1 with h | h
  · rw [min_eq_left h]
  · rw [min_eq_right h, Rat.cast_one, one_mul, Nat.floor_natCast]
    have : N ≤ ⌊(w : ℝ) * N⌋₊ := Nat.le_floor (le_mul_of_one_le_left (Nat.cast_nonneg _) (by exact_mod_cast h))
    omega

/-- **The part of a sweep is an explored cell.** -/
theorem part_eq {P : ℝ} {r : MosaicRequests} {m : MosaicMarks} {i : ℕ} {n a : S12.Address} {t u : MosaicTime}
    (hs : mosaicCaller x n = finiteCaller x a) {l k : ℕ} (hl : requestStep x P r m n t = l) (hk : requestStep x P r m n u = k)
    (hlen : (readMosaicPiece x P r m i (.sweep n t u)).events.length = k - l) (s w : ℚ) :
    (readMosaicPiece x P r m i (.sweep n t u)).part s w =
      exploredCell x a (l + ⌊((max s 0 : ℚ) : ℝ) * (k - l : ℕ)⌋₊) (l + ⌊((min w 1 : ℚ) : ℝ) * (k - l : ℕ)⌋₊) := by
  set p := readMosaicPiece x P r m i (.sweep n t u) with hpd
  have hev : p.events = ((requestTrace x a).drop l).take (k - l) := by
    rw [← P1374.trace_same hs, ← hl, ← hk]; rfl
  have hget : ∀ y, y < k - l → p.events[y]? = (requestTrace x a)[l + y]? := by
    intro y hy
    rw [hev, List.getElem?_take, ite_eq_left hy, List.getElem?_drop]
  have hbe : ∀ y e, y < k - l → (requestTrace x a)[l + y]? = some e → p.eventBefore y = requestState x a (l + y) := by
    intro y e hy he
    have h1 : p.eventBefore y = if y = 0 then requestState x a l else (p.events[y-1]?).map (·.after) := by
      rw [← P873.state_same hs, ← hl]; rfl
    rw [h1]
    split_ifs with h0
    · rw [h0, Nat.add_zero]
    · rw [hget _ (by omega)]
      cases hc : finiteCaller x a with
      | none => simp [requestTrace, hc] at he
      | some c =>
        simp only [requestTrace, requestState, hc, Option.map_some, Option.getD_some, Option.bind_some, Bind.bind,
          show l + y ≠ 0 by omega, ite_false, show l + y - 1 = l + (y - 1) by omega]
  ext z
  rw [mem_part (n := n) (t := t) (u := u) rfl, hlen, floor_low]
  constructor
  · rintro ⟨y, e, h1, h2, h3, h4⟩
    have h5 : y < k - l := hlen ▸ (List.getElem?_eq_some_iff.1 h3).1
    have h6 := (hget y h5).symm.trans h3
    rw [hbe y e h5 h6] at h4
    exact ⟨l + y, e, by omega, by have := (floor_high w _ y h5).2 h2; omega, h6, h4⟩
  · rintro ⟨y', e, h1, h2, h3, h4⟩
    obtain ⟨y, rfl⟩ := Nat.exists_eq_add_of_le (show l ≤ y' by omega)
    have h5 : y < k - l := by
      have h6 : ⌊((min w 1 : ℚ) : ℝ) * (k - l : ℕ)⌋₊ ≤ k - l := by
        refine Nat.floor_le_of_le ?_
        exact mul_le_of_le_one_left (Nat.cast_nonneg _) (by exact_mod_cast min_le_right w 1)
      omega
    refine ⟨y, e, by omega, (floor_high w _ y h5).1 (by omega), (hget y h5).trans h3, ?_⟩
    rwa [hbe y e h5 h3]

end Part

/-! ## One sample -/

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {m : MosaicMarks} {c : FiniteChartCode}

theorem step_of {x : PalmSample} {P : ℝ} {h i : ℕ} {r : MosaicRequest} (hr : (mosaicRequests h)[i]? = some r) (u : ℚ) :
    stepOf i u x (finiteMosaicPieces x P h m) = stepAt u (readMosaicPiece x P (mosaicRequests h) m i r) := by
  unfold stepOf
  rw [P1159.piece_at hr]; rfl

theorem reading_tendsto (hF : P1483.Full p ω) {n a : S12.Address} (hf : P873.Follows p ω n a) {i : ℕ} {u w : ℚ} {f k : ℕ → ℕ} {s τ : ℝ}
    (h1 : Tendsto (fun j => (f j : ℝ) / F05.peelingTime (p.scale j)) atTop (𝓝 s))
    (h2 : Tendsto (fun j => (k j : ℝ) / F05.peelingTime (p.scale j)) atTop (𝓝 τ))
    (h3 : ∀ᶠ j in atTop, stepOf i u (p.finite j ω) (finiteMosaicPieces (p.finite j ω) (p.scale j) c.key.requests m) = f j ∧
      stepOf i w (p.finite j ω) (finiteMosaicPieces (p.finite j ω) (p.scale j) c.key.requests m) = k j) :
    Tendsto (fun j => reading c i n u w (p.scale j) (p.finite j ω, m)) atTop (𝓝 (Encodable.encode a, s, τ)) := by
  refine Tendsto.prodMk_nhds ?_ (Tendsto.prodMk_nhds ?_ ?_)
  · exact tendsto_const_nhds.congr' ((code_ev hF hf).mono fun j hj => hj.symm)
  · exact h1.congr' (h3.mono fun j hj => by simp only [hj.1])
  · exact h2.congr' (h3.mono fun j hj => by simp only [hj.2])

/-- What is used at one sample. -/
structure Sharp (c : FiniteChartCode) (p : PrimaryData Ω) (ω : Ω) (m : MosaicMarks) : Prop where
  base : Base p ω
  good : ∀ A, Good (val (p.limit ω) A)
  quiet : Quiet (p.limit ω) m
  full : P1483.Full p ω
  free : ∀ a v, (p.limit ω).tree a = .inr v → P1472.Free m v
  real : ∀ᶠ j in atTop, c.Realized (p.finite j ω) (p.scale j) m

/-- The shape of a triple of limits, of the given kind. -/
def shapeOf (κ : ℕ) (y : Places3) : Shape := (κ, (Encodable.decode (α := S12.Address) y.1).getD [], y.2)

/-- The reading of the piece i converges, and the limit is the shape of the sets A. -/
def Settles (c : FiniteChartCode) (p : PrimaryData Ω) (ω : Ω) (m : MosaicMarks) (i κ : ℕ) (n : S12.Address) (u w : ℚ) (A : Parts p ω) : Prop :=
  ∃ y : Places3, Tendsto (fun j => reading c i n u w (p.scale j) (p.finite j ω, m)) atTop (𝓝 y) ∧ P1823.Follows p ω A (shapeOf κ y)

/-- **Sweeps.** -/
theorem sweep_settles (g : Sharp c p ω m) {i : ℕ} {n t u} (hr : (mosaicRequests c.key.requests)[i]? = some (.sweep n t u)) {s w : ℚ}
    (hsw : max s 0 < min w 1) : Settles c p ω m i 1 n (max s 0) (min w 1) fun j =>
      (readMosaicPiece (p.finite j ω) (p.scale j) (mosaicRequests c.key.requests) m i (.sweep n t u)).part s w := by
  have hl : P1311.Legal p ω m c.key.requests := g.real.mono fun j hj => hj.1.2.1
  obtain ⟨a, v, f, k, σ, τ, ha, hf, hst, hlife, c1, c2, h1, h2, h3⟩ :=
    sweep_ends g.base g.good g.quiet hl (g.real.mono fun j hj => hj.1.2.2.1) hr
  have hlt := h3.mono fun j hj => hj.1
  have s0 : 0 ≤ max s 0 := le_max_right _ _
  have w1 : min w 1 ≤ 1 := min_le_right _ _
  obtain ⟨σ₁, e1, q1, -⟩ := between_stop g.base (g.free a v ha) hst c1 c2 h1 h2 hlt s0 (hsw.le.trans w1)
  obtain ⟨σ₂, e2, -, q2⟩ := between_stop g.base (g.free a v ha) hst c1 c2 h1 h2 hlt (s0.trans hsw.le) w1
  have q1 := q1 (hsw.trans_le w1)
  have q2 := q2 (s0.trans_lt hsw)
  have hd : (0:ℝ) < (τ : ℝ) - σ := sub_pos.2 (NNReal.coe_lt_coe.2 hst)
  refine ⟨(Encodable.encode a, σ₁, σ₂), reading_tendsto g.full hf q1.1 q2.1 ?_, ?_⟩
  · filter_upwards [h3] with j ⟨_, w2, w3⟩
    rw [step_of hr, step_of hr]
    change requestStep _ _ _ m n t + ⌊_ * ((requestStep _ _ _ m n u - requestStep _ _ _ m n t : ℕ) : ℝ)⌋₊ = _ ∧
      requestStep _ _ _ m n t + ⌊_ * ((requestStep _ _ _ m n u - requestStep _ _ _ m n t : ℕ) : ℝ)⌋₊ = _
    rw [w2, w3]
    exact ⟨rfl, rfl⟩
  · have e : shapeOf 1 (Encodable.encode a, (σ₁:ℝ), (σ₂:ℝ)) = (1, a, (σ₁:ℝ), (σ₂:ℝ)) := by simp [shapeOf]
    rw [e]
    refine ⟨v, _, _, σ₁, σ₂, ha, rfl, rfl, ?_, ?_, q1, q2, ?_⟩
    · rw [← NNReal.coe_lt_coe, e1, e2]
      have : ((max s 0 : ℚ) : ℝ) < ((min w 1 : ℚ) : ℝ) := by exact_mod_cast hsw
      linarith [mul_lt_mul_of_pos_right this hd]
    · refine le_trans ?_ hlife
      have : ((min w 1 : ℚ) : ℝ) ≤ 1 := by exact_mod_cast w1
      rw [e2]
      linarith [mul_le_mul_of_nonneg_right this hd.le]
    · filter_upwards [h3, hf, hl.at hr] with j ⟨_, w2, w3⟩ w4 w5
      refine part_eq w4 w2 w3 ?_ s w
      rw [← w2, ← w3]
      exact w5.2.2.2.2.2.2

/-- **Terminals.** -/
theorem terminal_settles (g : Sharp c p ω m) {i : ℕ} {n t} (hr : (mosaicRequests c.key.requests)[i]? = some (.terminal n t)) (s w : ℚ) :
    Settles c p ω m i 2 n 0 0 fun j =>
      (readMosaicPiece (p.finite j ω) (p.scale j) (mosaicRequests c.key.requests) m i (.terminal n t)).part s w := by
  have hl : P1311.Legal p ω m c.key.requests := g.real.mono fun j hj => hj.1.2.1
  have hS := g.real.mono fun j hj => hj.1.2.2.1
  have hq := hl.positive
  have hV := hl.at hr
  obtain ⟨a, v, ha, hf⟩ := follow g.base n (hV.mono fun j hj => P1311.state_caller hj.2.1)
  have v1 := hV.mono fun j hj => hj.2.2.2.1
  obtain ⟨f, σ, hf1, hne, -, hf2⟩ := cut_end g.base g.good ha hf hq g.quiet v1
  have hst : ∀ᶠ j in atTop, (mosaicState (p.finite j ω) n (f j)).isSome := by
    filter_upwards [hV, hf2] with j h1 h2
    rw [← h2]; exact h1.2.1
  have q1 := stop_right g.base g.good ha hf hq g.quiet v1 hf1 hf2 fun i' I w1 w2 => by
    obtain ⟨j, z1, z2, z3, z4⟩ := (w1.and (w2.and (hf2.and hS))).exists
    exact terminal_avoids z4 hr z1 (by omega)
  refine ⟨(Encodable.encode a, σ, σ), reading_tendsto g.full hf q1.1 q1.1 ?_, ?_⟩
  · filter_upwards [hf2] with j w2
    rw [step_of hr, ← w2]
    simp only [stepAt, Rat.cast_zero, zero_mul, Nat.floor_zero, add_zero]
    exact ⟨rfl, rfl⟩
  · have e : shapeOf 2 (Encodable.encode a, (σ:ℝ), (σ:ℝ)) = (2, a, (σ:ℝ), (σ:ℝ)) := by simp [shapeOf]
    rw [e]
    refine ⟨v, f, σ, ha, rfl, (end_life g.base ha hf hf1 hst).lt_of_ne hne, q1, ?_⟩
    filter_upwards [hf2, hf, hst] with j w1 w2 w3
    obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 w3
    refine ⟨z, by rw [← P873.state_same w2]; exact hz, ?_⟩
    change ((mosaicState (p.finite j ω) n (requestStep (p.finite j ω) (p.scale j) (mosaicRequests c.key.requests) m n t)).map
      (fun z : PeelState (ST1.representative (p.finite j ω).2.1.1.1) => z.disk.cell)).getD ∅ = _
    rw [w1, hz]; rfl

/-- **Bridges.** -/
theorem bridge_settles (g : Sharp c p ω m) {i : ℕ} {n ε} (hr : (mosaicRequests c.key.requests)[i]? = some (.bridge n ε)) (s w : ℚ) :
    Settles c p ω m i 3 n 0 0 fun j =>
      (readMosaicPiece (p.finite j ω) (p.scale j) (mosaicRequests c.key.requests) m i (.bridge n ε)).part s w := by
  have hl : P1311.Legal p ω m c.key.requests := g.real.mono fun j hj => hj.1.2.1
  have hV := hl.at hr
  have hκ : 0 < ε := hl.positive _ (List.mem_of_getElem? hr) _ _ (.inl rfl)
  have hj1 : ∀ᶠ j in atTop, ∃ s e, mosaicJump (p.finite j ω) n (p.scale j) ε false (m.2[i]?.getD 0) = some (s, e) ∧
      (mosaicJumpIndices (p.finite j ω) n (p.scale j) ε false)[m.2[i]?.getD 0]? = some s ∧ (mosaicState (p.finite j ω) n s).isSome := by
    filter_upwards [hV] with j hj
    have h1 := hj.2.1
    simp only [readMosaicPiece, MosaicRequest.address] at h1
    cases hb : mosaicJump (p.finite j ω) n (p.scale j) ε false (m.2[i]?.getD 0) with
    | none => rw [hb] at h1; simp at h1
    | some q =>
      obtain ⟨s, e⟩ := q
      rw [hb] at h1
      refine ⟨s, e, rfl, ?_, h1⟩
      unfold mosaicJump at hb
      obtain ⟨s', h2, h3⟩ := Option.bind_eq_some_iff.1 hb
      obtain ⟨e', -, h4⟩ := Option.bind_eq_some_iff.1 h3
      cases h4
      exact h2
  obtain ⟨a, v, ha, hf⟩ := follow g.base n (hj1.mono fun j ⟨s, e, _, _, h⟩ => P1311.state_caller h)
  obtain ⟨I, τ, -, h0, hI, hsel⟩ := jump_selected g.base ha hκ (f := false) (r := m.2[i]?.getD 0)
    ((hj1.and hf).frequently.mono fun j ⟨⟨s, e, _, h1, _⟩, h2⟩ => by rw [← P1374.jumps_same h2, h1]; rfl)
  have key : ∀ᶠ j in atTop, ∃ e, mosaicJump (p.finite j ω) n (p.scale j) ε false (m.2[i]?.getD 0) = some (I j, e) ∧
      (mosaicState (p.finite j ω) n (I j)).isSome := by
    filter_upwards [hj1, hf, hsel] with j ⟨s, e, w1, w2, w3⟩ w4 w5
    rw [P1374.jumps_same w4, w5] at w2
    cases w2
    exact ⟨e, w1, w3⟩
  have ht := at_tendsto g.base ha hI
  refine ⟨(Encodable.encode a, τ, τ), reading_tendsto g.full hf ht ht ?_, ?_⟩
  · filter_upwards [key] with j ⟨e, w1, _⟩
    rw [step_of hr]
    simp only [stepAt, Rat.cast_zero, zero_mul, Nat.floor_zero, add_zero, readMosaicPiece, MosaicRequest.address, w1, and_self]
  · have e : shapeOf 3 (Encodable.encode a, (τ:ℝ), (τ:ℝ)) = (3, a, (τ:ℝ), (τ:ℝ)) := by simp [shapeOf]
    rw [e]
    refine ⟨v, I, τ, ha, rfl, (node_good g.good ha).last τ h0, h0, hI, ?_⟩
    filter_upwards [key, hf] with j ⟨e, w1, w2⟩ w3
    obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 w2
    refine ⟨z, by rw [← P873.state_same w3]; exact hz, ?_⟩
    simp only [MosaicPiece.part, MosaicPiece.cell, readMosaicPiece, MosaicRequest.address, w1, hz, Option.map_some, Option.getD_some]

end CriticalFK.P1866
