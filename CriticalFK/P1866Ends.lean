import CriticalFK.P1866Read
import CriticalFK.P1692

/-! P1866: at one good sample the two ends of a sweep, and the steps at a fraction between them, are stops in the sense of `P1823.Stop`. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1866
open S08 I01 P1153 P1374 P1160 P1823

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {m : MosaicMarks} {h : ℕ}

/-- The code of the caller is the code of its address. -/
theorem code_ev (hF : P1483.Full p ω) {n a : S12.Address} (hf : P873.Follows p ω n a) :
    ∀ᶠ j in atTop, codeOf (p.finite j ω) n = Encodable.encode a := by
  filter_upwards [hf, hF a, P1483.names_ev hF a] with j h1 ⟨d, h2, _⟩ h3
  have e : {N | ∃ b : S12.Address, Encodable.encode b = N ∧ mosaicCaller (p.finite j ω) n = finiteCaller (p.finite j ω) b} =
      {Encodable.encode a} := by
    ext N
    constructor
    · rintro ⟨b, rfl, h4⟩
      rw [h3 b d h2 (h4 ▸ h1 ▸ h2)]; rfl
    · rintro rfl
      exact ⟨a, rfl, h1⟩
  unfold codeOf
  rw [e, csInf_singleton]

/-- `P1160.end_of`, and the time is a cut. -/
theorem cut_end (g : Base p ω) (hG : ∀ A, Good (val (p.limit ω) A)) {a : S12.Address} {v} (hv : (p.limit ω).tree a = .inr v)
    {n : S12.Address} (hf : P873.Follows p ω n a) {q : MosaicRequests} (hq : Positive q) (hm : Quiet (p.limit ω) m) {t : MosaicTime}
    (h : ∀ᶠ j in atTop, ValidTime (p.finite j ω) (p.scale j) q m n t) :
    ∃ f s, End p ω a v f s ∧ (s : ℝ) ≠ (life v).toReal ∧ IsCut m v s ∧
      ∀ᶠ j in atTop, requestStep (p.finite j ω) (p.scale j) q m n t = f j := by
  have G0 := node_good hG hv
  cases t with
  | start =>
    refine ⟨fun _ => 0, 0, Or.inl ⟨G_zero _, fun j => by simp⟩, ?_, .inl rfl, Eventually.of_forall fun j => rfl⟩
    exact (ENNReal.toReal_pos G0.life_pos.ne' G0.life_top).ne
  | stop => obtain ⟨j, hj⟩ := h.exists; exact absurd rfl hj.2.1
  | mark lo hi k =>
    obtain ⟨j, hj⟩ := h.exists
    obtain ⟨h1, h0, h2, -⟩ := hj.1
    obtain ⟨h3, h4⟩ := hm lo hi k h0 a v hv
    have e : ((mosaicTime m (.mark lo hi k)).toNNReal : ℝ) = mosaicTime m (.mark lo hi k) := Real.coe_toNNReal _ (h1.trans h2.le)
    refine ⟨_, _, Or.inl ⟨h3, fun j => rfl⟩, by rw [e]; exact h4, .inr (.inr ⟨lo, hi, k, by exact_mod_cast h1, h0, e⟩),
      Eventually.of_forall fun j => ?_⟩
    rw [e]
    rfl
  | beforeJump i =>
    obtain ⟨I, τ, -, h1, h2, h3⟩ := designated_limit g hv hf hq (i := i) (h.mono fun j hj => hj.2.2 i (Or.inl rfl))
    refine ⟨I, τ, Or.inr ⟨h1, I, 0, zero_le_one, h2, Eventually.of_forall fun j => rfl⟩, (G0.last τ h1).ne, .inr (.inl h1),
      h3.mono fun j hj => ?_⟩
    simp only [requestStep, hj, Option.getD_some]
  | afterJump i =>
    obtain ⟨I, τ, -, h1, h2, h3⟩ := designated_limit g hv hf hq (i := i) (h.mono fun j hj => hj.2.2 i (Or.inr rfl))
    refine ⟨fun j => I j + 1, τ, Or.inr ⟨h1, I, 1, le_rfl, h2, Eventually.of_forall fun j => rfl⟩, (G0.last τ h1).ne, .inr (.inl h1),
      h3.mono fun j hj => ?_⟩
    simp only [requestStep, hj, Option.map_some, Option.getD_some]

/-- A sweep does not contain the step of a designated jump. -/
theorem sweep_avoids {x : PalmSample} {P : ℝ} (hS : (finiteMosaicPieces x P h m).Pairwise MosaicPiece.Separate)
    {i₀ i s : ℕ} {n : S12.Address} {t u : MosaicTime} (hr : (mosaicRequests h)[i₀]? = some (.sweep n t u))
    (hd : designatedStep x P (mosaicRequests h) m n i = some s)
    (h1 : requestStep x P (mosaicRequests h) m n t ≤ s) (h2 : s < requestStep x P (mosaicRequests h) m n u) : False := by
  obtain ⟨r, hi, ha, hj, h3, h4⟩ := P1692.designated_piece hd
  have g1 := P1159.piece_at (x := x) (P := P) (m := m) hr
  have g2 := P1159.piece_at (x := x) (P := P) (m := m) hi
  have e1 : (readMosaicPiece x P (mosaicRequests h) m i₀ (.sweep n t u)).first ≤ s := h1
  have e2 : s < (readMosaicPiece x P (mosaicRequests h) m i₀ (.sweep n t u)).last := h2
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

/-- A terminal does not begin before a designated jump. -/
theorem terminal_avoids {x : PalmSample} {P : ℝ} (hS : (finiteMosaicPieces x P h m).Pairwise MosaicPiece.Separate)
    {i₀ i s : ℕ} {n : S12.Address} {t : MosaicTime} (hr : (mosaicRequests h)[i₀]? = some (.terminal n t))
    (hd : designatedStep x P (mosaicRequests h) m n i = some s)
    (h1 : requestStep x P (mosaicRequests h) m n t ≤ s) : False := by
  obtain ⟨r, hi, ha, hj, h3, h4⟩ := P1692.designated_piece hd
  have g1 := P1159.piece_at (x := x) (P := P) (m := m) hr
  have g2 := P1159.piece_at (x := x) (P := P) (m := m) hi
  have e1 : (readMosaicPiece x P (mosaicRequests h) m i₀ (.terminal n t)).first ≤ s := h1
  have w := List.pairwise_iff_getElem.1 hS
  obtain ⟨l1, g1⟩ := List.getElem?_eq_some_iff.1 g1
  obtain ⟨l2, g2⟩ := List.getElem?_eq_some_iff.1 g2
  rcases lt_trichotomy i₀ i with hl | rfl | hl
  · have := w _ _ l1 l2 hl
    rw [g1, g2] at this
    unfold MosaicPiece.Separate at this
    rw [P562.readMosaicPiece_request, P562.readMosaicPiece_request] at this
    cases r <;> simp only [MosaicRequest.isJump, Bool.false_eq_true] at hj <;>
      simp only [MosaicRequest.address] at this ha <;> have := this ha <;> omega
  · rw [hr] at hi; cases hi; cases hj
  · have := w _ _ l2 l1 hl
    rw [g1, g2] at this
    unfold MosaicPiece.Separate at this
    rw [P562.readMosaicPiece_request, P562.readMosaicPiece_request] at this
    cases r <;> simp only [MosaicRequest.isJump, Bool.false_eq_true] at hj <;>
      simp only [MosaicRequest.address] at this ha <;> have := this ha <;> omega

/-- An end which is not the step at a designated jump is a stop on the right side of a jump. -/
theorem stop_right (g : Base p ω) (hG : ∀ A, Good (val (p.limit ω) A)) {a : S12.Address} {v} (hv : (p.limit ω).tree a = .inr v)
    {n : S12.Address} (hf : P873.Follows p ω n a) {q : MosaicRequests} (hq : Positive q) (hm : Quiet (p.limit ω) m) {t : MosaicTime}
    (h : ∀ᶠ j in atTop, ValidTime (p.finite j ω) (p.scale j) q m n t) {f : ℕ → ℕ} {s : ℝ≥0} (hs : End p ω a v f s)
    (hfs : ∀ᶠ j in atTop, requestStep (p.finite j ω) (p.scale j) q m n t = f j)
    (hno : ∀ (i : ℕ) (I : ℕ → ℕ), (∀ᶠ j in atTop, designatedStep (p.finite j ω) (p.scale j) q m n i = some (I j)) → (∀ᶠ j in atTop, f j = I j) → False) :
    Stop p ω a v 1 f s := by
  refine ⟨hs.tendsto g hv, fun h0 => ?_⟩
  obtain ⟨i, I', q1, q2⟩ := P1692.jump_end g hG hv hf hq hm h hs hfs h0
  obtain ⟨-, I, c, hc, r1, r2⟩ := hs.resolve_left fun h => h0 h.1
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hc with rfl | rfl
  · refine (hno i I' q2 ?_).elim
    filter_upwards [r2, r1.same g hv q1] with j w1 w2
    rw [w1, w2, add_zero]
  · exact ⟨I, r1, r2⟩

theorem stop_left (g : Base p ω) (hG : ∀ A, Good (val (p.limit ω) A)) {a : S12.Address} {v} (hv : (p.limit ω).tree a = .inr v)
    {n : S12.Address} (hf : P873.Follows p ω n a) {q : MosaicRequests} (hq : Positive q) (hm : Quiet (p.limit ω) m) {t : MosaicTime}
    (h : ∀ᶠ j in atTop, ValidTime (p.finite j ω) (p.scale j) q m n t) {f : ℕ → ℕ} {s : ℝ≥0} (hs : End p ω a v f s)
    (hfs : ∀ᶠ j in atTop, requestStep (p.finite j ω) (p.scale j) q m n t = f j)
    (hno : ∀ (i : ℕ) (I : ℕ → ℕ), (∀ᶠ j in atTop, designatedStep (p.finite j ω) (p.scale j) q m n i = some (I j)) → (∀ᶠ j in atTop, f j = I j + 1) → False) :
    Stop p ω a v 0 f s := by
  refine ⟨hs.tendsto g hv, fun h0 => ?_⟩
  obtain ⟨i, I', q1, q2⟩ := P1692.jump_end g hG hv hf hq hm h hs hfs h0
  obtain ⟨-, I, c, hc, r1, r2⟩ := hs.resolve_left fun h => h0 h.1
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hc with rfl | rfl
  · exact ⟨I, r1, r2⟩
  · refine (hno i I' q2 ?_).elim
    filter_upwards [r2, r1.same g hv q1] with j w1 w2
    rw [w1, w2]

/-- **The two ends of a sweep.** -/
theorem sweep_ends (g : Base p ω) (hG : ∀ A, Good (val (p.limit ω) A)) (hm : Quiet (p.limit ω) m) (hl : P1311.Legal p ω m h)
    (hS : ∀ᶠ j in atTop, (finiteMosaicPieces (p.finite j ω) (p.scale j) h m).Pairwise MosaicPiece.Separate)
    {i : ℕ} {n : S12.Address} {t u : MosaicTime} (hr : (mosaicRequests h)[i]? = some (.sweep n t u)) :
    ∃ a v f k, ∃ s τ : ℝ≥0, (p.limit ω).tree a = .inr v ∧ P873.Follows p ω n a ∧ s < τ ∧ (τ : ℝ) ≤ (life v).toReal ∧
      IsCut m v s ∧ IsCut m v τ ∧ Stop p ω a v 1 f s ∧ Stop p ω a v 0 k τ ∧ ∀ᶠ j in atTop, f j < k j ∧
        requestStep (p.finite j ω) (p.scale j) (mosaicRequests h) m n t = f j ∧
        requestStep (p.finite j ω) (p.scale j) (mosaicRequests h) m n u = k j := by
  have hq := hl.positive
  have hV := hl.at hr
  obtain ⟨a, v, ha, hf⟩ := follow g n (hV.mono fun j hj => P1311.state_caller hj.2.1)
  have v1 := hV.mono fun j hj => hj.2.2.2.1
  have v2 := hV.mono fun j hj => hj.2.2.2.2.1
  obtain ⟨f, s, hf1, -, c1, hf2⟩ := cut_end g hG ha hf hq hm v1
  obtain ⟨k, τ, hk1, -, c2, hk2⟩ := cut_end g hG ha hf hq hm v2
  have hlt : ∀ᶠ j in atTop, f j < k j := by
    filter_upwards [hV, hf2, hk2] with j h1 h2 h3
    rw [← h2, ← h3]; exact h1.2.2.2.2.2.1
  have hst : s < τ := by
    obtain ⟨δ, h1, h2⟩ := P1692.sweep_long g hG hm hl hS hr
    have h3 : δ ≤ (τ : ℝ) - s := by
      refine ge_of_tendsto ((hk1.tendsto g ha).sub (hf1.tendsto g ha)) ?_
      filter_upwards [h2, hf2, hk2, hlt] with j w1 w2 w3 w4
      rwa [w2, w3, Nat.cast_sub w4.le, sub_div (k j : ℝ)] at w1
    exact NNReal.coe_lt_coe.1 (by linarith)
  refine ⟨a, v, f, k, s, τ, ha, hf, hst, ?_, c1, c2, stop_right g hG ha hf hq hm v1 hf1 hf2 fun i' I w1 w2 => ?_,
    stop_left g hG ha hf hq hm v2 hk1 hk2 fun i' I w1 w2 => ?_, ?_⟩
  · refine end_life g ha hf hk1 ?_
    filter_upwards [hV, hk2] with j h1 h2
    rw [← h2]; exact h1.2.2.1
  · obtain ⟨j, z1, z2, z3, z4, z5, z6⟩ := (w1.and (w2.and (hf2.and (hk2.and (hlt.and hS))))).exists
    exact sweep_avoids z6 hr z1 (by omega) (by omega)
  · obtain ⟨j, z1, z2, z3, z4, z5, z6⟩ := (w1.and (w2.and (hf2.and (hk2.and (hlt.and hS))))).exists
    exact sweep_avoids z6 hr z1 (by omega) (by omega)
  · filter_upwards [hlt, hf2, hk2] with j w1 w2 w3
    exact ⟨w1, w2, w3⟩

/-! ## Fractions -/

/-- Steps at a fraction. -/
def between (u : ℚ) (f k : ℕ → ℕ) (j : ℕ) : ℕ := f j + ⌊(u : ℝ) * (k j - f j : ℕ)⌋₊

theorem between_tendsto {T : ℕ → ℝ} (hT : Tendsto T atTop atTop) {f k : ℕ → ℕ} {s τ : ℝ} (h1 : Tendsto (fun j => (f j : ℝ) / T j) atTop (𝓝 s))
    (h2 : Tendsto (fun j => (k j : ℝ) / T j) atTop (𝓝 τ)) (hlt : ∀ᶠ j in atTop, f j < k j) {u : ℚ} (hu : 0 ≤ u) :
    Tendsto (fun j => (between u f k j : ℝ) / T j) atTop (𝓝 (s + u * (τ - s))) := by
  have hu' : (0:ℝ) ≤ u := by exact_mod_cast hu
  have h3 : Tendsto (fun j => (u : ℝ) * ((k j : ℝ) / T j - (f j : ℝ) / T j)) atTop (𝓝 (u * (τ - s))) := (h2.sub h1).const_mul _
  have h4 : Tendsto (fun j => 1 / T j) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hT
  have h5 : Tendsto (fun j => ((⌊(u : ℝ) * (k j - f j : ℕ)⌋₊ : ℕ) : ℝ) / T j) atTop (𝓝 (u * (τ - s))) := by
    have h6 := h3.sub h4
    rw [sub_zero] at h6
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h6 h3 ?_ ?_
    · filter_upwards [hlt, hT.eventually_gt_atTop 0] with j w1 w2
      rw [← sub_div, ← mul_div_assoc, ← sub_div, ← Nat.cast_sub w1.le]
      exact div_le_div_of_nonneg_right (by linarith [Nat.lt_floor_add_one ((u : ℝ) * (k j - f j : ℕ))]) w2.le
    · filter_upwards [hlt, hT.eventually_gt_atTop 0] with j w1 w2
      rw [← sub_div, ← mul_div_assoc, ← Nat.cast_sub w1.le]
      exact div_le_div_of_nonneg_right (Nat.floor_le (by positivity)) w2.le
  refine (h1.add h5).congr fun j => ?_
  rw [between, Nat.cast_add, add_div]

theorem between_zero (f k : ℕ → ℕ) : between 0 f k = f := by funext j; simp [between]

theorem between_one {f k : ℕ → ℕ} {j : ℕ} (h : f j < k j) : between 1 f k j = k j := by
  simp only [between, Rat.cast_one, one_mul, Nat.floor_natCast]; omega

/-- **A fraction between two stops is a stop.** -/
theorem between_stop (g : Base p ω) {a : S12.Address} {v} (hF : P1472.Free m v)
    {f k : ℕ → ℕ} {s τ : ℝ≥0} (hst : s < τ) (c1 : IsCut m v s) (c2 : IsCut m v τ) (h1 : Stop p ω a v 1 f s) (h2 : Stop p ω a v 0 k τ)
    (hlt : ∀ᶠ j in atTop, f j < k j) {u : ℚ} (h0 : 0 ≤ u) (h3 : u ≤ 1) : ∃ σ : ℝ≥0, (σ : ℝ) = s + u * ((τ : ℝ) - s) ∧
      (u < 1 → Stop p ω a v 1 (between u f k) σ) ∧ (0 < u → Stop p ω a v 0 (between u f k) σ) := by
  have hu : (0:ℝ) ≤ u := by exact_mod_cast h0
  have hd : (0:ℝ) < (τ : ℝ) - s := sub_pos.2 (NNReal.coe_lt_coe.2 hst)
  have hnn : (0:ℝ) ≤ s + u * ((τ : ℝ) - s) := add_nonneg s.2 (mul_nonneg hu hd.le)
  have ht := between_tendsto (T_atTop g.scale) h1.1 h2.1 hlt h0
  rcases h0.eq_or_lt with rfl | h0
  · refine ⟨s, by simp, fun _ => by rwa [between_zero], fun h => absurd h (lt_irrefl _)⟩
  rcases h3.eq_or_lt with rfl | h3
  · refine ⟨τ, by simp, fun h => absurd h (lt_irrefl _), fun _ => ⟨?_, fun h => ?_⟩⟩
    · exact h2.1.congr' (hlt.mono fun j hj => by simp only [between_one hj])
    · obtain ⟨I, w1, w2⟩ := h2.2 h
      refine ⟨I, w1, ?_⟩
      filter_upwards [hlt, w2] with j hj hj'
      rw [between_one hj, hj']
  · refine ⟨⟨_, hnn⟩, rfl, fun _ => ⟨ht, fun h => ?_⟩, fun _ => ⟨ht, fun h => ?_⟩⟩ <;>
      exact absurd (hF.2 s τ c1 c2 hst.ne u h0 h3 _ rfl) h

end CriticalFK.P1866
