import CriticalFK.P966Fine
import CriticalFK.P1819Coords
import CriticalFK.I01DefsChartCuts

/-! P1819: the sweeps of `P966Fine` at a sample which is only `Fit`; the axes of a realized chart converge. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1819
open S08 I01 P1153 P1374 P966

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {m : MosaicMarks}
variable {h n : ℕ} {b : S12.Address} {y z : MosaicTime} {a : S12.Address} {v : S12.PrimaryNode}

theorem time_flat (g : Fit p ω m) (hv : (p.limit ω).tree a = .inr v) (y : MosaicTime)
    (hy : y = .start ∨ ∃ lo hi k, y = .mark lo hi k) (hi : y.Interior m) : ∃ s : ℝ≥0, G (path v) s = 0 ∧ ∀ j,
      requestStep (p.finite j ω) (p.scale j) (mosaicRequests h) m b y = ⌊F05.peelingTime (p.scale j) * s⌋₊ := by
  rcases hy with rfl | ⟨lo, hi', k, rfl⟩
  · exact ⟨0, P966.G_zero _, fun j => by simp [requestStep]⟩
  · have h0 : 0 ≤ mosaicTime m (.mark lo hi' k) := hi.1.trans hi.2.2.1.le
    refine ⟨(mosaicTime m (.mark lo hi' k)).toNNReal, g.quiet a v hv lo hi' k hi.1 hi.2.1, fun j => ?_⟩
    rw [Real.coe_toNNReal _ h0]; rfl

theorem sweep_cuts (g : Fit p ω m) (hc : Adm p ω m h) (hr : (mosaicRequests h)[n]? = some (.sweep b y z)) :
    ∃ a v, ∃ s t : ℝ≥0, (p.limit ω).tree a = .inr v ∧ P873.Follows p ω b a ∧
      StartAt p ω a v (fun j => requestStep (p.finite j ω) (p.scale j) (mosaicRequests h) m b y) s ∧
      StopAt p ω a v (fun j => requestStep (p.finite j ω) (p.scale j) (mosaicRequests h) m b z) t := by
  have g0 := g.base
  have h0 : ∀ᶠ j in atTop, (readMosaicPiece (p.finite j ω) (p.scale j) (mosaicRequests h) m n (.sweep b y z)).Valid
      (p.scale j) (mosaicRequests h) m := hc.mono fun j hj => hj.2.1 _ (P1311.piece_mem hr)
  obtain ⟨a, v, hv, hf⟩ := P1374.follow g0 b (h0.mono fun j hj => P1311.state_caller hj.2.1)
  have hT : ∀ᶠ j in atTop, ValidTime (p.finite j ω) (p.scale j) (mosaicRequests h) m b y ∧
      ValidTime (p.finite j ω) (p.scale j) (mosaicRequests h) m b z := h0.mono fun j hj => ⟨hj.2.2.2.1, hj.2.2.2.2.1⟩
  have hE : ∀ᶠ j in atTop, ∀ i, y ≠ .beforeJump i ∧ z ≠ .afterJump i := hc.mono fun j hj => sweep_ends hj hr
  obtain ⟨j₀, ⟨hy, hz⟩, he⟩ := (hT.and hE).exists
  have hs : ∃ s, StartAt p ω a v (fun j => requestStep (p.finite j ω) (p.scale j) (mosaicRequests h) m b y) s := by
    cases y with
    | mark lo hi k => obtain ⟨s, h1, h2⟩ := time_flat g hv _ (.inr ⟨lo, hi, k, rfl⟩) hy.1; exact ⟨s, .inl ⟨h1, h2⟩⟩
    | start => obtain ⟨s, h1, h2⟩ := time_flat g hv _ (.inl rfl) hy.1; exact ⟨s, .inl ⟨h1, h2⟩⟩
    | stop => exact absurd rfl hy.2.1
    | beforeJump i => exact absurd rfl (he i).1
    | afterJump i =>
      obtain ⟨I, τ, -, h1, h2, h3⟩ := P1374.designated_limit g0 hv hf (positive_of hc)
        (hT.mono fun j hj => hj.1.2.2 i (.inr rfl))
      refine ⟨τ, .inr ⟨h1, At.congr h2 ?_, ?_⟩⟩ <;> filter_upwards [h3] with j hj <;> simp [requestStep, hj]
  have ht : ∃ s, StopAt p ω a v (fun j => requestStep (p.finite j ω) (p.scale j) (mosaicRequests h) m b z) s := by
    cases z with
    | mark lo hi k => obtain ⟨s, h1, h2⟩ := time_flat g hv _ (.inr ⟨lo, hi, k, rfl⟩) hz.1; exact ⟨s, .inl ⟨h1, h2⟩⟩
    | start => obtain ⟨s, h1, h2⟩ := time_flat g hv _ (.inl rfl) hz.1; exact ⟨s, .inl ⟨h1, h2⟩⟩
    | stop => exact absurd rfl hz.2.1
    | afterJump i => exact absurd rfl (he i).2
    | beforeJump i =>
      obtain ⟨I, τ, -, h1, h2, h3⟩ := P1374.designated_limit g0 hv hf (positive_of hc)
        (hT.mono fun j hj => hj.2.2.2 i (.inl rfl))
      refine ⟨τ, .inr ⟨h1, At.congr h2 ?_⟩⟩
      filter_upwards [h3] with j hj
      simp [requestStep, hj]
  obtain ⟨s, hs⟩ := hs
  obtain ⟨t, ht⟩ := ht
  exact ⟨a, v, s, t, hv, hf, hs, ht⟩

/-- The word of sweep number `i` is a window of the trace of a primary caller. -/
theorem word_limit (g : Fit p ω m) (hc : Adm p ω m h) (i : ℕ) :
    (∃ y, Tendsto (fun j => ((actualSweep (p.finite j ω) (p.scale j) h m i).length : ℝ) / F05.peelingTime (p.scale j))
      atTop (𝓝 y)) ∧
    ∃ y, Tendsto (fun j => stepWordPath (p.scale j) ((actualSweep (p.finite j ω) (p.scale j) h m i).map Prod.fst))
      atTop (𝓝 y) := by
  rcases P1311.ranked h MosaicRequest.isSweep i with h1 | ⟨n, r, h1, h2, h3⟩
  · have e : ∀ j, actualSweep (p.finite j ω) (p.scale j) h m i = [] := fun j => sweep_of_none (h1 _ _ _)
    simp only [e, List.length_nil, List.map_nil, stepWordPath_nil, Nat.cast_zero, zero_div]
    exact ⟨⟨_, tendsto_const_nhds⟩, ⟨_, tendsto_const_nhds⟩⟩
  cases r <;> simp only [MosaicRequest.isSweep, Bool.false_eq_true] at h2
  rename_i b y z
  obtain ⟨a, v, s, t, hv, hf, hs, ht⟩ := sweep_cuts g hc h1
  have g0 := g.base
  set f := fun j => requestStep (p.finite j ω) (p.scale j) (mosaicRequests h) m b y with hfd
  set k := fun j => requestStep (p.finite j ω) (p.scale j) (mosaicRequests h) m b z with hkd
  have hV : ∀ᶠ j in atTop, f j < k j ∧
      ((((mosaicTrace (p.finite j ω) b).drop (f j)).take (k j - f j)).length = k j - f j) := hc.mono fun j hj => by
    have := hj.2.1 _ (P1311.piece_mem h1)
    exact ⟨this.2.2.2.2.2.1, this.2.2.2.2.2.2⟩
  have hw : ∀ j, actualSweep (p.finite j ω) (p.scale j) h m i =
      (((mosaicTrace (p.finite j ω) b).drop (f j)).take (k j - f j)).map eventDecoration := fun j => by
    unfold actualSweep pieceWithSweep
    rw [h3]; rfl
  constructor
  · refine ⟨_, ((ht.tendsto g0 hv).sub (hs.tendsto g0 hv)).congr' ?_⟩
    filter_upwards [hV] with j ⟨h4, h5⟩
    rw [hw, List.length_map, h5, Nat.cast_sub h4.le, sub_div]
  · refine ⟨_, window_limit g0 hv hs ht (hV.mono fun j hj => hj.1.le) ?_⟩
    filter_upwards [hV, hf, g0.scale.eventually_gt_atTop 1] with j ⟨h4, h5⟩ h6 hP d hd u
    have e1 : mosaicTrace (p.finite j ω) b = callerTrace (p.finite j ω).2.1 d := by
      rw [P1374.trace_same h6]; simp [requestTrace, hd]
    have h7 : k j ≤ (callerTrace (p.finite j ω).2.1 d).length := by
      rw [List.length_take, List.length_drop, e1] at h5
      omega
    rw [← word_cut _ d hP h4.le h7 u, hw, e1, List.map_map]
    rfl

/-- **The axes of a chart which is realized from some size on converge.** -/
theorem axes_limit (g : Fit p ω m) {c : FiniteChartCode} (hc : ∀ᶠ j in atTop, c.Realized (p.finite j ω) (p.scale j) m) :
    ∃ w, Tendsto (fun j => finiteScales c (p.finite j ω) (p.scale j) m) atTop (𝓝 w) := by
  have hA : Adm p ω m c.key.requests := hc.mono fun j hj => hj.1
  have hw := word_limit g hA
  choose y hy using fun i => (hw i).1
  choose z hz using fun i => (hw i).2
  refine ⟨(fun i => if i < c.key.schema.first.length then limitCoordinate p c (ω, m) i else 0,
    fun i => if i < c.key.schema.sweeps then y i else 0, z), ?_⟩
  refine Tendsto.prodMk_nhds (tendsto_pi_nhds.2 fun i => ?_) (Tendsto.prodMk_nhds (tendsto_pi_nhds.2 fun i => ?_) (tendsto_pi_nhds.2 hz))
  · by_cases h : i < c.key.schema.first.length
    · simp only [h, dite_true, ite_true]; exact coordinate_limit g hc ⟨i, h⟩
    · simp only [h, dite_false, ite_false]; exact tendsto_const_nhds
  · by_cases h : i < c.key.schema.sweeps
    · simp only [h, dite_true, ite_true]
      refine (hy i).congr' ?_
      filter_upwards [hc] with j hj
      rw [P562.actualSweep_length c _ _ m hj ⟨i, h⟩]
    · simp only [h, dite_false, ite_false]; exact tendsto_const_nhds

end CriticalFK.P1819
