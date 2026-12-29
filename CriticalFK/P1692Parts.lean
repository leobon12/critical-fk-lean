import CriticalFK.P560Plan
import CriticalFK.P1160
import CriticalFK.P1118Block

/-! P1692: sweeps and the continuations of terminals have positive limiting durations. The ends of a sweep are neutral marks or
steps at jumps of the limiting route. If both ends have the same limit, the sweep is the step of a designated jump alone, and
this step belongs to the request of the jump. A stop has its limit before the lifetime. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1692
open S08 I01 P1153 P1374 P1160

/-- The deterministic conditions hold at almost every sample of both kinds of extractions. -/
theorem base_ae {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} (hp : P560.Kind p) (h1 : CriticalFK.S48.TreeExists)
    (h3 : CriticalFK.S48.FanTheorem) : ∀ᵐ ω ∂p.law, Base p ω ∧ ∀ A, Good (val (p.limit ω) A) := by
  have hreq : PrimaryRequests p := by
    rcases hp with ⟨h, -⟩ | ⟨n, h⟩
    · exact h.2.2.2.2.2.2.2.2.2.2.1
    · exact h.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨-, -, hP, -, hlab, hmesh, -⟩ := hp.basic
  filter_upwards [hp.nice h1 h3, hlab, hmesh, hreq] with ω hN q1 q2 q3
  have hG := fun A => (hN A).good
  have node := fun a => (q1 a).2.2.2
  obtain ⟨v, hv⟩ := present_all hG []
  exact ⟨⟨hP, node, q2.2.2.2.1, fun a v hv => (node_good hG hv).life_top, (hG []).root,
    P1153.blue_limit hP hv (node []), fun a i => P1153.requested node q3 a i, fun a v hv => (node_good hG hv).free⟩, hG⟩

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {m : MosaicMarks}

/-- An end at a jump is the step of a designated jump, or the step after it. -/
theorem jump_end (g : Base p ω) (hG : ∀ A, Good (val (p.limit ω) A)) {a : S12.Address} {v} (hv : (p.limit ω).tree a = .inr v)
    {n : S12.Address} (hf : P873.Follows p ω n a) {q : MosaicRequests} (hq : Positive q) (hm : Quiet (p.limit ω) m) {t : MosaicTime}
    (h : ∀ᶠ j in atTop, ValidTime (p.finite j ω) (p.scale j) q m n t) {f : ℕ → ℕ} {s : ℝ≥0} (hs : End p ω a v f s)
    (hfs : ∀ᶠ j in atTop, requestStep (p.finite j ω) (p.scale j) q m n t = f j) (h0 : G (path v) s ≠ 0) :
    ∃ i I, At p ω a v I s ∧ ∀ᶠ j in atTop, designatedStep (p.finite j ω) (p.scale j) q m n i = some (I j) := by
  have key : ∀ (I : ℕ → ℕ) (c : ℕ) τ, At p ω a v I τ → (∀ᶠ j in atTop, f j = I j + c) → τ = s := fun I c τ hI hc => by
    have h2 := ((at_tendsto g hv hI).add ((tendsto_const_nhds (x := (c:ℝ))).div_atTop (T_atTop g.scale)))
    rw [add_zero] at h2
    refine NNReal.coe_injective (tendsto_nhds_unique (h2.congr' ?_) (hs.tendsto g hv))
    filter_upwards [hc] with j hj
    rw [hj, Nat.cast_add, add_div]
  cases t with
  | start =>
    exfalso
    have h2 : Tendsto (fun j => (f j : ℝ) / T p j) atTop (𝓝 0) :=
      tendsto_const_nhds.congr' (hfs.mono fun j hj => by
        change (0:ℝ) = (f j : ℝ) / T p j
        rw [← hj]; simp [requestStep])
    have h3 := tendsto_nhds_unique (hs.tendsto g hv) h2
    rw [NNReal.coe_eq_zero.1 h3] at h0
    exact h0 (G_zero _)
  | stop => obtain ⟨j, hj⟩ := h.exists; exact absurd rfl hj.2.1
  | mark lo hi k =>
    exfalso
    obtain ⟨j, hj⟩ := h.exists
    obtain ⟨h1, h2, h3, -⟩ := hj.1
    have hpos : 0 ≤ mosaicTime m (.mark lo hi k) := h1.trans h3.le
    have h4 := (tendsto_nat_floor_mul_div_atTop (R := ℝ) hpos).comp (T_atTop g.scale)
    have h5 := tendsto_nhds_unique (hs.tendsto g hv) (h4.congr' (hfs.mono fun j hj => by
      change _ = (f j : ℝ) / T p j
      rw [← hj]; simp only [Function.comp, requestStep]; rw [mul_comm]))
    have h6 := (hm lo hi k h2 a v hv).1
    rw [← h5, Real.toNNReal_coe] at h6
    exact h0 h6
  | beforeJump i =>
    obtain ⟨I, τ, -, h1, h2, h3⟩ := designated_limit g hv hf hq (i := i) (h.mono fun j hj => hj.2.2 i (Or.inl rfl))
    obtain rfl := key I 0 τ h2 (by filter_upwards [hfs, h3] with j h4 h5; rw [← h4]; simp [requestStep, h5])
    exact ⟨i, I, h2, h3⟩
  | afterJump i =>
    obtain ⟨I, τ, -, h1, h2, h3⟩ := designated_limit g hv hf hq (i := i) (h.mono fun j hj => hj.2.2 i (Or.inr rfl))
    obtain rfl := key I 1 τ h2 (by filter_upwards [hfs, h3] with j h4 h5; rw [← h4]; simp [requestStep, h5])
    exact ⟨i, I, h2, h3⟩

/-- The piece of the request which designates a step of the caller n. -/
theorem designated_piece {x : PalmSample} {P : ℝ} {q : MosaicRequests} {n : S12.Address} {i s : ℕ}
    (h : designatedStep x P q m n i = some s) : ∃ r, q[i]? = some r ∧ r.address = n ∧ r.isJump = true ∧
      (readMosaicPiece x P q m i r).first = s ∧ (readMosaicPiece x P q m i r).last = s + 1 := by
  have key : ∀ ε f, (mosaicJumpIndices x n P ε f)[m.2[i]?.getD 0]? = some s →
      ∃ e, mosaicJump x n P ε f (m.2[i]?.getD 0) = some (s, e) := by
    intro ε f hs
    have h1 := List.mem_range.1 (List.mem_filter.1 (List.mem_of_getElem? hs)).1
    exact ⟨(mosaicTrace x n)[s], by simp [mosaicJump, hs, List.getElem?_eq_getElem h1]⟩
  unfold designatedStep at h
  cases hr : q[i]? with
  | none => simp [hr] at h
  | some r =>
    cases r with
    | bridge b ε | face b ε | chunk b ε t u =>
      simp only [hr] at h
      split_ifs at h with hb
      subst hb
      obtain ⟨e, he⟩ := key _ _ h
      refine ⟨_, rfl, rfl, rfl, ?_, ?_⟩ <;> simp only [readMosaicPiece, MosaicRequest.address, he]
    | _ => simp [hr] at h

/-- A sweep does not contain the step of a designated jump alone. -/
theorem sweep_not_jump {x : PalmSample} {P : ℝ} {h : ℕ} (hS : (finiteMosaicPieces x P h m).Pairwise MosaicPiece.Separate)
    {i₀ i s : ℕ} {n : S12.Address} {t u : MosaicTime} (hr : (mosaicRequests h)[i₀]? = some (.sweep n t u))
    (hd : designatedStep x P (mosaicRequests h) m n i = some s)
    (h1 : requestStep x P (mosaicRequests h) m n t = s) (h2 : requestStep x P (mosaicRequests h) m n u = s + 1) : False := by
  obtain ⟨r, hi, ha, hj, h3, h4⟩ := designated_piece hd
  have g1 := P1159.piece_at (x := x) (P := P) (m := m) hr
  have g2 := P1159.piece_at (x := x) (P := P) (m := m) hi
  have e1 : (readMosaicPiece x P (mosaicRequests h) m i₀ (.sweep n t u)).first = s := h1
  have e2 : (readMosaicPiece x P (mosaicRequests h) m i₀ (.sweep n t u)).last = s + 1 := h2
  have w := List.pairwise_iff_getElem.1 hS
  obtain ⟨l1, g1⟩ := List.getElem?_eq_some_iff.1 g1
  obtain ⟨l2, g2⟩ := List.getElem?_eq_some_iff.1 g2
  rcases lt_trichotomy i₀ i with hl | rfl | hl
  · have := w _ _ l1 l2 hl
    rw [g1, g2] at this
    unfold MosaicPiece.Separate at this
    rw [P562.readMosaicPiece_request, P562.readMosaicPiece_request] at this
    cases r <;> simp only [MosaicRequest.isJump, Bool.false_eq_true] at hj <;>
      simp only [MosaicRequest.isJump, MosaicRequest.address, Bool.false_eq_true, false_and, or_false] at this ha <;>
      have := this ha.symm <;> omega
  · rw [hr] at hi; cases hi; cases hj
  · have := w _ _ l2 l1 hl
    rw [g1, g2] at this
    unfold MosaicPiece.Separate at this
    rw [P562.readMosaicPiece_request, P562.readMosaicPiece_request] at this
    cases r <;> simp only [MosaicRequest.isJump, Bool.false_eq_true] at hj <;>
      simp only [MosaicRequest.isJump, MosaicRequest.address, Bool.false_eq_true, false_and, and_false, or_false] at this ha <;>
      have := this ha <;> omega

/-- **A sweep has a positive limiting duration.** -/
theorem sweep_long (g : Base p ω) (hG : ∀ A, Good (val (p.limit ω) A)) (hm : Quiet (p.limit ω) m) {h : ℕ}
    (hl : P1311.Legal p ω m h) (hS : ∀ᶠ j in atTop, (finiteMosaicPieces (p.finite j ω) (p.scale j) h m).Pairwise MosaicPiece.Separate)
    {i : ℕ} {n : S12.Address} {t u : MosaicTime} (hr : (mosaicRequests h)[i]? = some (.sweep n t u)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ j in atTop, δ ≤ ((requestStep (p.finite j ω) (p.scale j) (mosaicRequests h) m n u -
      requestStep (p.finite j ω) (p.scale j) (mosaicRequests h) m n t : ℕ) : ℝ) / T p j := by
  have hq := hl.positive
  have hV := hl.at hr
  obtain ⟨a, v, ha, hf⟩ := follow g n (hV.mono fun j hj => P1311.state_caller hj.2.1)
  have G0 := node_good hG ha
  have v1 := hV.mono fun j hj => hj.2.2.2.1
  have v2 := hV.mono fun j hj => hj.2.2.2.2.1
  obtain ⟨f, s, hf1, -, hf2⟩ := end_of g hG ha hf hq hm v1
  obtain ⟨k, τ, hk1, -, hk2⟩ := end_of g hG ha hf hq hm v2
  have hlt : ∀ᶠ j in atTop, f j < k j := by
    filter_upwards [hV, hf2, hk2] with j h1 h2 h3
    rw [← h2, ← h3]; exact h1.2.2.2.2.2.1
  have hst : s ≤ τ := by
    rw [← NNReal.coe_le_coe]
    refine le_of_tendsto_of_tendsto (hf1.tendsto g ha) (hk1.tendsto g ha) ?_
    filter_upwards [hlt, (T_atTop g.scale).eventually_gt_atTop 0] with j h1 h2
    exact (div_le_div_iff_of_pos_right h2).2 (by exact_mod_cast h1.le)
  have hne : s ≠ τ := by
    rintro rfl
    by_cases h0 : G (path v) s = 0
    · obtain ⟨-, q1⟩ := hf1.resolve_right fun h => h.1 h0
      obtain ⟨-, q2⟩ := hk1.resolve_right fun h => h.1 h0
      obtain ⟨j, hj⟩ := hlt.exists
      rw [q1, q2] at hj; omega
    · obtain ⟨i', I₀, hI₀, hd⟩ := jump_end g hG ha hf hq hm v1 hf1 hf2 h0
      obtain ⟨-, I, c, hc, q1, q2⟩ := hf1.resolve_left fun h => h0 h.1
      obtain ⟨-, I', c', hc', q1', q2'⟩ := hk1.resolve_left fun h => h0 h.1
      obtain ⟨j, w1, w2, w3, w4, w5, w6, w7, w8⟩ := (q2.and (q2'.and ((q1.same g ha q1').and
        (hlt.and ((q1.same g ha hI₀).and (hd.and (hS.and (hf2.and hk2)))))))).exists
      exact sweep_not_jump w7 hr w6 (by rw [w8.1]; omega) (by rw [w8.2]; omega)
  have hpos : (0:ℝ) < τ - s := sub_pos.2 (NNReal.coe_lt_coe.2 (hst.lt_of_ne hne))
  refine ⟨((τ : ℝ) - s) / 2, half_pos hpos, ?_⟩
  filter_upwards [((hk1.tendsto g ha).sub (hf1.tendsto g ha)).eventually_const_lt (half_lt_self hpos), hf2, hk2, hlt] with j w1 w2 w3 w4
  rw [w2, w3, Nat.cast_sub w4.le, sub_div (k j : ℝ)]
  exact w1.le

/-- **The continuation of a terminal has a positive limiting duration.** -/
theorem terminal_long (g : Base p ω) (hG : ∀ A, Good (val (p.limit ω) A)) (hm : Quiet (p.limit ω) m) {h : ℕ}
    (hl : P1311.Legal p ω m h) {i : ℕ} {n : S12.Address} {t : MosaicTime} (hr : (mosaicRequests h)[i]? = some (.terminal n t)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ j in atTop, δ ≤ (((mosaicTrace (p.finite j ω) n).length -
      requestStep (p.finite j ω) (p.scale j) (mosaicRequests h) m n t : ℕ) : ℝ) / T p j := by
  have hq := hl.positive
  have hV := hl.at hr
  obtain ⟨a, v, ha, hf⟩ := follow g n (hV.mono fun j hj => P1311.state_caller hj.2.1)
  obtain ⟨f, s, hf1, hne, hf2⟩ := end_of g hG ha hf hq hm (hV.mono fun j hj => hj.2.2.2.1)
  have hst : ∀ᶠ j in atTop, (mosaicState (p.finite j ω) n (f j)).isSome := by
    filter_upwards [hV, hf2] with j h1 h2
    rw [← h2]; exact h1.2.1
  have hpos : 0 < (life v).toReal - s := sub_pos.2 ((end_life g ha hf hf1 hst).lt_of_ne hne)
  refine ⟨((life v).toReal - s) / 2, half_pos hpos, ?_⟩
  filter_upwards [((node_parts g.scale ha (g.node a) (g.life a v ha)).2.1.sub (hf1.tendsto g ha)).eventually_const_lt (half_lt_self hpos),
    hf2, hf, hst] with j w1 w2 w3 w4
  rw [w2, Nat.cast_sub (state_length w4), trace_same w3, sub_div (_ : ℝ) (f j : ℝ)]
  exact w1.le

end CriticalFK.P1692
#print axioms CriticalFK.P1692.base_ae
#print axioms CriticalFK.P1692.sweep_long
#print axioms CriticalFK.P1692.terminal_long
