import CriticalFK.P966Sweep
import CriticalFK.P1341Neutral
import CriticalFK.P1302Borel
import CriticalFK.P1189Sizes
import CriticalFK.P966Actual

/-! P966: good samples, their subsequences, and the limits of the sweeps of a realized chart at a good sample. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P966
open S08 I01 P1153 P1374

/-- What the limits of a chart need from one sample with its marks. -/
structure Fine {Ω : Type} [MeasurableSpace Ω] (p : PrimaryData Ω) (ω : Ω) (m : MosaicMarks) : Prop where
  good : P1311.Good p ω
  seeds : P1311.SeedRange p ω
  marks : P1311.MarkLimits p (ω, m)
  quiet : ∀ a v, (p.limit ω).tree a = .inr v → ∀ (lo hi : ℚ) k (σ : ℝ≥0), lo < hi →
    (σ : ℝ) = mosaicTime m (.mark lo hi k) → G (path v) σ = 0

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {m : MosaicMarks}

theorem fine_ae (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem)
    (hp : IsMarkedPrimaryExtraction p) : ∀ᵐ z ∂p.law.prod mosaicMarkLaw, Fine p z.1 z.2 := by
  have pp : IsProbabilityMeasure p.law := hp.1.2.2.1.1
  have h := P1341.ready_ae h1 h3 hp
  have hn : ∀ᵐ ω ∂p.law, ∀ a, Tendsto (fun j => finitePrimary (p.finite j ω) (p.scale j) (pairAreaUnit (p.scale j)) a)
      atTop (𝓝 ((p.limit ω).tree a)) := (P872.labels_of_marked hp).mono fun ω h a => (h a).2.2.2
  filter_upwards [h, Measure.quasiMeasurePreserving_fst.ae (P1311.seed_range hp.1), P1311.mark_limits hp.1 hn] with z k1 k2 k3
  exact ⟨k1.good, k2, k3, k1.neutral.quiet⟩

theorem base_of (g : P1311.Good p ω) : Base p ω := ⟨g.scale, g.node, g.ring, g.life, g.len, g.blue, g.req, g.free⟩

theorem tame_of (g : P1311.Good p ω) : P1189.Tame p ω := ⟨g.scale, g.node, g.ring, g.life, g.len, g.blue⟩

/-- One sample along a subsequence of sizes, as an extraction with one point. -/
def sub (p : PrimaryData Ω) (ω : Ω) (φ : ℕ → ℕ) : PrimaryData Unit :=
  ⟨Measure.dirac (), p.scale ∘ φ, fun j _ => p.finite (φ j) ω, fun _ => p.limit ω, fun _ j => p.placement ω (φ j)⟩

theorem Fine.sub (g : Fine p ω m) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) : Fine (sub p ω φ) () m where
  good := {
    scale := g.good.scale.comp hφ
    node := fun a => (g.good.node a).comp hφ
    src := fun a => (g.good.src a).comp hφ
    tgt := fun a i => (g.good.tgt a i).comp hφ
    ring := fun a ε hε => hφ.eventually (g.good.ring a ε hε)
    slice := fun ε hε => ⟨hφ.eventually (g.good.slice ε hε).1, fun a => hφ.eventually ((g.good.slice ε hε).2 a)⟩
    life := g.good.life
    len := g.good.len
    blue := g.good.blue.comp hφ
    req := fun a i h => by
      obtain ⟨f, ε, r, η, h1, h2, h3⟩ := g.good.req a i (hφ.frequently h)
      exact ⟨f, ε, r, η, h1, h2, hφ.eventually h3⟩
    free := g.good.free }
  seeds j q := g.seeds (φ j) q
  marks a ha s lo hi k h1 h2 := by
    obtain ⟨w, hw⟩ := g.marks a ha s lo hi k h1 h2
    exact ⟨w, hw.comp hφ⟩
  quiet := g.quiet

/-- A limit along every subsequence of an event gives the hypothesis of `OT.of_tendsto`. -/
theorem along {E : Type*} [TopologicalSpace E] {S : ℕ → Prop} {h : ℕ → E} [Nonempty E]
    (H : ∀ φ : ℕ → ℕ, StrictMono φ → (∀ j, S (φ j)) → ∃ z, Tendsto (fun j => h (φ j)) atTop (𝓝 z)) :
    ∃ z, ∀ U ∈ 𝓝 z, ∀ᶠ j in atTop, S j → h j ∈ U := by
  by_cases hf : {j | S j}.Finite
  · refine ⟨Classical.ofNonempty, fun U _ => ?_⟩
    obtain ⟨B, hB⟩ := hf.bddAbove
    filter_upwards [eventually_gt_atTop B] with j hj hs
    exact absurd (hB hs) (by omega)
  · have hi : {j | S j}.Infinite := hf
    obtain ⟨z, hz⟩ := H (Nat.nth S) (Nat.nth_strictMono hi) (Nat.nth_mem_of_infinite hi)
    refine ⟨z, fun U hU => ?_⟩
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hz.eventually hU)
    filter_upwards [eventually_ge_atTop (Nat.nth S N)] with j hj hs
    have h1 := hN (Nat.count S j) ((Nat.nth_strictMono hi).le_iff_le.1 (by rwa [Nat.nth_count hs]))
    rwa [Nat.nth_count hs] at h1

/-! ### The ends of a sweep -/

theorem G_zero (x : S12.SidePath) : G x 0 = 0 := by
  have h0 : Function.leftLim (tot x) 0 = tot x 0 := by
    apply leftLim_eq_of_eq_bot
    have : Iio (0 : ℝ≥0) = ∅ := by ext; simp
    rw [this, nhdsWithin_empty]
  rw [G, h0, sub_self]

theorem At.congr {a v I J τ} (h : At p ω a v I τ) (hIJ : ∀ᶠ j in atTop, I j = J j) : At p ω a v J τ := by
  obtain ⟨e, he, H⟩ := h
  refine ⟨e, he, fun ε hε => ?_⟩
  filter_upwards [H ε hε, hIJ] with j h1 h2
  rwa [← h2]

/-- The chart is admissible at all sizes from some size on. -/
def Adm (p : PrimaryData Ω) (ω : Ω) (m : MosaicMarks) (h : ℕ) : Prop :=
  ∀ᶠ j in atTop, finiteMosaicAdmissible (p.finite j ω) (p.scale j) h m

variable {h n : ℕ} {b : S12.Address} {y z : MosaicTime} {a : S12.Address} {v : S12.PrimaryNode}

theorem positive_of (hc : Adm p ω m h) : P1374.Positive (mosaicRequests h) :=
  P1311.Legal.positive (p := p) (ω := ω) (m := m) (hc.mono fun _ hj => hj.2.1)

theorem time_flat (g : Fine p ω m) (hv : (p.limit ω).tree a = .inr v) (y : MosaicTime)
    (hy : y = .start ∨ ∃ lo hi k, y = .mark lo hi k) (hi : y.Interior m) : ∃ s : ℝ≥0, G (path v) s = 0 ∧ ∀ j,
      requestStep (p.finite j ω) (p.scale j) (mosaicRequests h) m b y = ⌊F05.peelingTime (p.scale j) * s⌋₊ := by
  rcases hy with rfl | ⟨lo, hi', k, rfl⟩
  · exact ⟨0, G_zero _, fun j => by simp [requestStep]⟩
  · have h0 : 0 ≤ mosaicTime m (.mark lo hi' k) := hi.1.trans hi.2.2.1.le
    refine ⟨(mosaicTime m (.mark lo hi' k)).toNNReal, g.quiet a v hv lo hi' k _ hi.2.1 (Real.coe_toNNReal _ h0), fun j => ?_⟩
    rw [Real.coe_toNNReal _ h0]; rfl

theorem sweep_cuts (g : Fine p ω m) (hc : Adm p ω m h) (hr : (mosaicRequests h)[n]? = some (.sweep b y z)) :
    ∃ a v, ∃ s t : ℝ≥0, (p.limit ω).tree a = .inr v ∧ P873.Follows p ω b a ∧
      StartAt p ω a v (fun j => requestStep (p.finite j ω) (p.scale j) (mosaicRequests h) m b y) s ∧
      StopAt p ω a v (fun j => requestStep (p.finite j ω) (p.scale j) (mosaicRequests h) m b z) t := by
  have g0 := base_of g.good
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

/-! ### Limits of the sweeps -/

theorem sweep_of_none {x : PalmSample} {P : ℝ} {i : ℕ}
    (h1 : pieceWithSweep (finiteMosaicPieces x P h m) i = none) : actualSweep x P h m i = [] := by simp [actualSweep, h1]

/-- The word of sweep number `i` is a window of the trace of a primary caller. -/
theorem word_limit (g : Fine p ω m) (hc : Adm p ω m h) (i : ℕ) :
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
  have g0 := base_of g.good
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

end CriticalFK.P966
