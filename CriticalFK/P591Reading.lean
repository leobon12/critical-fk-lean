import CriticalFK.I01DefsActualSurface
import CriticalFK.P502ObservationTopology
import CriticalFK.P49NormalizeMeasurable

/-! Places of closed sets, read through countably many unions of balls: the change of chart, and
`BlockProtects` as a statement about ONE closed set. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal
namespace CriticalFK.P591
open I01

/-- The reading of a set by all rational unions of balls. -/
def placesOf (A : Set ST1.Sphere) : ℕ → Bool := fun i => decide (A ∩ ballUnion i).Nonempty

theorem ballUnion_open (i : ℕ) : IsOpen (ballUnion i) := P502.region_open _ _

theorem ballUnion_code (c : RegionCode) : ballUnion (Encodable.encode c) = region c 0 := by
  simp [ballUnion]

theorem upperLimit_closed (A : ℕ → Set ST1.Sphere) : IsClosed (spatialUpperLimit A) :=
  isClosed_iInter fun _ => isClosed_closure

theorem upperLimit_image (G : ST1.Sphere ≃ₜ ST1.Sphere) (A : ℕ → Set ST1.Sphere) :
    spatialUpperLimit (fun j => G '' A j) = G '' spatialUpperLimit A := by
  unfold spatialUpperLimit
  rw [image_iInter G.bijective]
  refine iInter_congr fun k => ?_
  rw [G.image_closure]
  simp only [image_iUnion]

/-- A compact set misses the upper limit exactly if it has a neighbourhood which misses all late
sets of the sequence. -/
theorem disjoint_upperLimit_iff (A : ℕ → Set ST1.Sphere) (C : Set ST1.Sphere) (hC : IsCompact C) :
    Disjoint C (spatialUpperLimit A) ↔
      ∃ U, IsOpen U ∧ C ⊆ U ∧ ∀ᶠ j in atTop, ¬ (A j ∩ U).Nonempty := by
  constructor
  · intro h
    have hd : ∃ k, Disjoint C (closure (⋃ j ≥ k, A j)) := by
      by_contra hn
      push Not at hn
      have hne : (⋂ k : ℕ, C ∩ closure (⋃ j ≥ k, A j)).Nonempty := by
        refine IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed _ ?_ ?_ ?_ ?_
        · intro k
          refine inter_subset_inter_right _ (closure_mono ?_)
          exact iUnion₂_mono' fun j hj => ⟨j,(Nat.le_succ k).trans hj,subset_rfl⟩
        · exact fun k => not_disjoint_iff_nonempty_inter.1 (hn k)
        · exact hC.inter_right isClosed_closure
        · exact fun k => hC.isClosed.inter isClosed_closure
      obtain ⟨z,hz⟩ := hne
      rw [mem_iInter] at hz
      exact disjoint_left.1 h (hz 0).1 (mem_iInter.2 fun k => (hz k).2)
    obtain ⟨k,hk⟩ := hd
    refine ⟨(closure (⋃ j ≥ k, A j))ᶜ,isClosed_closure.isOpen_compl,
      disjoint_left.1 hk,?_⟩
    filter_upwards [eventually_ge_atTop k] with j hj
    rintro ⟨z,hz,hz'⟩
    exact hz' (subset_closure (mem_iUnion₂.2 ⟨j,hj,hz⟩))
  · rintro ⟨U,hU,hCU,hA⟩
    obtain ⟨k,hk⟩ := eventually_atTop.1 hA
    rw [disjoint_left]
    intro z hz hu
    obtain ⟨w,hwU,hw⟩ := mem_closure_iff.1 (mem_iInter.1 hu k) U hU (hCU hz)
    obtain ⟨j,hj,hwj⟩ := mem_iUnion₂.1 hw
    exact hk j hj ⟨w,hwj,hwU⟩

/-! The balls with rational data are a basis, and their finite unions fit between a compact set and
an open one. -/

theorem center_dense : DenseRange rationalCenter := by
  have h1 : DenseRange (fun q : ℚ × ℚ => (((q.1 : ℝ),(q.2 : ℝ)) : ℝ × ℝ)) :=
    Rat.denseRange_cast.prodMap Rat.denseRange_cast
  have h2 : Continuous (fun p : ℝ × ℝ => (IGBlueprint.pt ((p.1 : ℂ) + Complex.I * (p.2 : ℂ)) : ST1.Sphere)) :=
    OnePoint.continuous_coe.comp (by fun_prop)
  have h3 : DenseRange (fun p : ℝ × ℝ => (IGBlueprint.pt ((p.1 : ℂ) + Complex.I * (p.2 : ℂ)) : ST1.Sphere)) := by
    refine DenseRange.comp (g := ((↑) : ℂ → OnePoint ℂ)) OnePoint.denseRange_coe
      (Function.Surjective.denseRange fun z => ⟨(z.re,z.im),?_⟩) OnePoint.continuous_coe
    simpa [mul_comm] using Complex.re_add_im z
  have h4 := h3.comp h1 h2
  refine h4.mono ?_
  rintro _ ⟨q,rfl⟩
  exact ⟨(q.1,q.2,0),by simp [rationalCenter]⟩

theorem ball_basis {U : Set ST1.Sphere} (hU : IsOpen U) {z : ST1.Sphere} (hz : z ∈ U) :
    ∃ v : RationalBall, z ∈ Metric.ball (rationalCenter v) (v.2.2 : ℝ) ∧
      Metric.ball (rationalCenter v) (v.2.2 : ℝ) ⊆ U := by
  obtain ⟨ε,hε,hb⟩ := Metric.isOpen_iff.1 hU z hz
  obtain ⟨r,hr,hr'⟩ := exists_rat_btwn (half_pos hε)
  obtain ⟨v,hv⟩ := center_dense.exists_dist_lt z hr
  refine ⟨(v.1,v.2.1,r),hv,fun w hw => hb ?_⟩
  have h1 : dist w (rationalCenter v) < r := hw
  have : dist w z ≤ dist w (rationalCenter v) + dist (rationalCenter v) z := dist_triangle _ _ _
  rw [dist_comm] at hv
  exact Metric.mem_ball.2 (by linarith)

theorem exists_ballUnion {C U : Set ST1.Sphere} (hC : IsCompact C) (hU : IsOpen U) (h : C ⊆ U) :
    ∃ i, C ⊆ ballUnion i ∧ ballUnion i ⊆ U := by
  obtain ⟨t,ht⟩ := hC.elim_finite_subcover
    (fun v : {v : RationalBall // Metric.ball (rationalCenter v) (v.2.2 : ℝ) ⊆ U} =>
      Metric.ball (rationalCenter v.1) (v.1.2.2 : ℝ)) (fun _ => Metric.isOpen_ball)
    (fun z hz => by
      obtain ⟨v,hv,hv'⟩ := ball_basis hU (h hz)
      exact mem_iUnion.2 ⟨⟨v,hv'⟩,hv⟩)
  refine ⟨Encodable.encode (t.toList.map Subtype.val),?_,?_⟩ <;> rw [ballUnion_code]
  · intro z hz
    obtain ⟨v,hv,hzv⟩ := mem_iUnion₂.1 (ht hz)
    refine mem_iUnion₂.2 ⟨v.1,List.mem_map.2 ⟨v,Finset.mem_toList.2 hv,rfl⟩,?_⟩
    simpa using hzv
  · refine iUnion₂_subset fun v hv => ?_
    obtain ⟨w,_,rfl⟩ := List.mem_map.1 hv
    simpa using w.2

/-! Change of the chart. -/

theorem gauge_measurable (g : ReadChart) (z : ST1.Sphere) :
    Measurable fun s : S09.SphereSample => gaugeMap g s z := by
  by_cases hg : g = .marks
  · simp only [gaugeMap, hg, ite_true, S16.prescribedNormalization]
    exact P49.measurable_normalizingMap_inverse.comp (measurable_snd.prodMk measurable_const)
  · simp only [gaugeMap, hg, ite_false]
    exact measurable_const

/-- The chart g puts the ball union l well inside the ball union i. -/
def Inside (g : ReadChart) (l n i : ℕ) : Set S09.SphereSample :=
  {s | ∀ k, TopologicalSpace.denseSeq ST1.Sphere k ∈ ballUnion l →
    (n : ℝ≥0∞)⁻¹ ≤ Metric.infEDist (gaugeMap g s (TopologicalSpace.denseSeq ST1.Sphere k))
      (ballUnion i)ᶜ}

theorem inside_measurable (g : ReadChart) (l n i : ℕ) : MeasurableSet (Inside g l n i) := by
  have : Inside g l n i = ⋂ k, ⋂ (_ : TopologicalSpace.denseSeq ST1.Sphere k ∈ ballUnion l),
      {s | (n : ℝ≥0∞)⁻¹ ≤ Metric.infEDist
        (gaugeMap g s (TopologicalSpace.denseSeq ST1.Sphere k)) (ballUnion i)ᶜ} := by
    ext s; simp [Inside]
  rw [this]
  exact .iInter fun k => .iInter fun _ => measurableSet_le measurable_const
    (Metric.continuous_infEDist.measurable.comp (gauge_measurable g _))

/-- Reading of the image under the chart g, from the sphere and the places of the set. -/
def gaugeRead (g : ReadChart) (v : S09.SphereSample × (ℕ → Bool)) : ℕ → Bool := fun i =>
  decide (∃ l n : ℕ, v.2 l = true ∧ v.1 ∈ Inside g l n i)

theorem gaugeRead_measurable (g : ReadChart) : Measurable (gaugeRead g) := by
  refine measurable_pi_iff.2 fun i => measurable_to_bool ?_
  have : (fun v => gaugeRead g v i) ⁻¹' {true} = ⋃ l : ℕ, ⋃ n : ℕ,
      ({v | v.2 l = true} ∩ {v : S09.SphereSample × (ℕ → Bool) | v.1 ∈ Inside g l n i}) := by
    ext v; simp [gaugeRead]
  rw [this]
  refine .iUnion fun l => .iUnion fun n => .inter ?_ (measurable_fst (inside_measurable g l n i))
  exact measurableSet_eq_fun ((measurable_pi_apply l).comp measurable_snd) measurable_const

theorem gaugeRead_eq (g : ReadChart) (s : S09.SphereSample) (A : Set ST1.Sphere) :
    placesOf (gaugeMap g s '' A) = gaugeRead g (s,placesOf A) := by
  funext i
  simp only [placesOf, gaugeRead, decide_eq_true_eq]
  refine decide_eq_decide.2 ⟨?_,?_⟩
  · rintro ⟨_,⟨z,hz,rfl⟩,hi⟩
    have hpos : Metric.infEDist (gaugeMap g s z) (ballUnion i)ᶜ ≠ 0 := fun h0 =>
      ((Metric.mem_iff_infEDist_zero_of_closed (ballUnion_open i).isClosed_compl).2 h0) hi
    obtain ⟨n,hn⟩ := ENNReal.exists_inv_nat_lt hpos
    have hopen : IsOpen {w | (n : ℝ≥0∞)⁻¹ < Metric.infEDist (gaugeMap g s w) (ballUnion i)ᶜ} :=
      isOpen_lt continuous_const (Metric.continuous_infEDist.comp (gaugeMap g s).continuous)
    obtain ⟨l,hl,hl'⟩ := exists_ballUnion (isCompact_singleton (x := z)) hopen
      (singleton_subset_iff.2 hn)
    exact ⟨l,n,⟨z,hz,hl rfl⟩,fun k hk => (hl' hk).le⟩
  · rintro ⟨l,n,⟨z,hz,hl⟩,hs⟩
    refine ⟨_,⟨z,hz,rfl⟩,?_⟩
    have hc : IsClosed {w | (n : ℝ≥0∞)⁻¹ ≤ Metric.infEDist (gaugeMap g s w) (ballUnion i)ᶜ} :=
      isClosed_le continuous_const (Metric.continuous_infEDist.comp (gaugeMap g s).continuous)
    have hz' : z ∈ closure (ballUnion l ∩ range (TopologicalSpace.denseSeq ST1.Sphere)) :=
      (TopologicalSpace.denseRange_denseSeq _).open_subset_closure_inter (ballUnion_open l) hl
    have h1 : (n : ℝ≥0∞)⁻¹ ≤ Metric.infEDist (gaugeMap g s z) (ballUnion i)ᶜ := by
      refine closure_minimal ?_ hc hz'
      rintro _ ⟨hw,k,rfl⟩
      exact hs k hw
    by_contra hn
    rw [Metric.infEDist_zero_of_mem hn] at h1
    simp at h1

/-! `BlockProtects` through one closed set. -/

/-- All flags which are not in the region of block b. -/
def uncovered (c : FiniteChartCode) (b : Fin c.blocks) (x : PalmSample) (P : ℝ) (m : MosaicMarks) :
    Set (ST1.FlagSphere (ST1.representative x.2.1.1.1).1.val) :=
  ⋃ t : ST1.Flag (ST4.size x.1),
    ⋃ (_ : ¬ Set.range (ST1.flagInclusion (ST1.representative x.2.1.1.1).1.val t) ⊆
      blockRegion c b x P m),
      Set.range (ST1.flagInclusion (ST1.representative x.2.1.1.1).1.val t)

variable {Ω : Type} [MeasurableSpace Ω]

theorem protects_iff_open (g : ReadChart) (x : RawSurfaceData Ω) (c : FiniteChartCode)
    (b : Fin c.blocks) (K : Set ℂ) (z : Ω × MosaicMarks) :
    BlockProtects g x c b K z ↔ (∃ U, IsOpen U ∧ (IGBlueprint.pt '' K : Set ST1.Sphere) ⊆ U ∧
      ∀ᶠ j in atTop, ¬ ((gaugePlacement g x z.1 j '' uncovered c b (x.primary.finite j z.1)
        (x.primary.scale j) z.2) ∩ U).Nonempty) ∧ PiecesNear g x c b K z := by
  refine and_congr_left fun _ => ?_
  constructor
  · rintro ⟨O,hO,hK,h⟩
    refine ⟨IGBlueprint.pt '' O,OnePoint.isOpenEmbedding_coe.isOpenMap O hO,image_mono hK,?_⟩
    filter_upwards [h] with j hj
    rintro ⟨_,⟨q,hq,rfl⟩,hU⟩
    obtain ⟨t,ht,hqt⟩ := mem_iUnion₂.1 hq
    exact ht (hj t ⟨_,⟨q,hqt,rfl⟩,hU⟩)
  · rintro ⟨U,hU,hK,h⟩
    refine ⟨IGBlueprint.pt ⁻¹' U,hU.preimage OnePoint.continuous_coe,image_subset_iff.1 hK,?_⟩
    filter_upwards [h] with j hj t
    intro S
    rintro ⟨_,⟨q,hq,rfl⟩,hO⟩
    by_contra hn
    exact hj ⟨_,⟨q,mem_iUnion₂.2 ⟨t,hn,hq⟩,rfl⟩,image_preimage_subset _ _ hO⟩

theorem gaugePlacement_image (g : ReadChart) (x : RawSurfaceData Ω) (ω : Ω)
    (A : ∀ j, Set (ST1.FlagSphere (ST1.representative (x.primary.finite j ω).2.1.1.1).1.val)) :
    spatialUpperLimit (fun j => gaugePlacement g x ω j '' A j) =
      gaugeMap g (x.sphere ω).1 '' spatialUpperLimit fun j => x.primary.placement ω j '' A j := by
  rw [← upperLimit_image]
  congr 1; funext j
  rw [image_image]; rfl

/-- Sets whose limit places leave room for a compact K: read by one union of balls. -/
theorem room_reading (g : ReadChart) (x : RawSurfaceData Ω) (ω : Ω) (K : Set ℂ) (hK : IsCompact K)
    (A : ∀ j, Set (ST1.FlagSphere (ST1.representative (x.primary.finite j ω).2.1.1.1).1.val)) :
    (∃ U, IsOpen U ∧ (IGBlueprint.pt '' K : Set ST1.Sphere) ⊆ U ∧
      ∀ᶠ j in atTop, ¬ ((gaugePlacement g x ω j '' A j) ∩ U).Nonempty) ↔
    ∃ l, (IGBlueprint.pt '' K : Set ST1.Sphere) ⊆ ballUnion l ∧
      gaugeRead g ((x.sphere ω).1,placesOf (spatialUpperLimit fun j => x.primary.placement ω j '' A j)) l = false := by
  have hC : IsCompact (IGBlueprint.pt '' K : Set ST1.Sphere) := hK.image OnePoint.continuous_coe
  rw [← disjoint_upperLimit_iff _ _ hC, gaugePlacement_image, ← gaugeRead_eq]
  simp only [placesOf, decide_eq_false_iff_not, not_nonempty_iff_eq_empty]
  constructor
  · intro h
    have hcl : IsClosed (gaugeMap g (x.sphere ω).1 '' spatialUpperLimit fun j => x.primary.placement ω j '' A j) :=
      (gaugeMap g (x.sphere ω).1).isClosedMap _ (upperLimit_closed _)
    obtain ⟨l,hl,hl'⟩ := exists_ballUnion hC hcl.isOpen_compl fun w hw => disjoint_left.1 h hw
    exact ⟨l,hl,eq_empty_of_forall_notMem fun w hw => hl' hw.2 hw.1⟩
  · rintro ⟨l,hl,he⟩
    exact disjoint_left.2 fun w hw hw' => (he ▸ (⟨hw',hl hw⟩ : w ∈ _ ∩ ballUnion l) : w ∈ (∅ : Set _))

/-- The places of the uncovered flags leave room for K exactly if they do so in the limit. -/
theorem covers_iff (g : ReadChart) (x : RawSurfaceData Ω) (c : FiniteChartCode)
    (b : Fin c.blocks) (K : Set ℂ) (hK : IsCompact K) (z : Ω × MosaicMarks) :
    (∃ U, IsOpen U ∧ (IGBlueprint.pt '' K : Set ST1.Sphere) ⊆ U ∧
      ∀ᶠ j in atTop, ¬ ((gaugePlacement g x z.1 j '' uncovered c b (x.primary.finite j z.1)
        (x.primary.scale j) z.2) ∩ U).Nonempty) ↔ ∃ l, (IGBlueprint.pt '' K : Set ST1.Sphere) ⊆ ballUnion l ∧
      gaugeRead g ((x.sphere z.1).1,placesOf (spatialUpperLimit fun j =>
        x.primary.placement z.1 j '' uncovered c b (x.primary.finite j z.1)
          (x.primary.scale j) z.2)) l = false :=
  room_reading g x z.1 K hK _

theorem room_measurable {V : Type*} [MeasurableSpace V] {W : V → ℕ → Bool} (hW : Measurable W) (C : Set ST1.Sphere) :
    MeasurableSet {v | ∃ l, C ⊆ ballUnion l ∧ W v l = false} := by
  have : {v | ∃ l, C ⊆ ballUnion l ∧ W v l = false} = ⋃ l : ℕ, ⋃ (_ : C ⊆ ballUnion l), {v | W v l = false} := by
    ext v; simp
  rw [this]
  exact .iUnion fun l => .iUnion fun _ => measurableSet_eq_fun ((measurable_pi_apply l).comp hW) measurable_const

/-- The event "the places W leave room for C, and so do the places W' i for all i outside of a list" is Borel. -/
theorem protects_measurable {V : Type*} [MeasurableSpace V] {W : V → ℕ → Bool} {W' : ℕ → V → ℕ → Bool} (hW : Measurable W)
    (hW' : ∀ i, Measurable (W' i)) (C : Set ST1.Sphere) (l : List ℕ) :
    MeasurableSet {v | (∃ l, C ⊆ ballUnion l ∧ W v l = false) ∧ ∀ i, i ∉ l → ∃ l, C ⊆ ballUnion l ∧ W' i v l = false} := by
  have : {v | (∃ l, C ⊆ ballUnion l ∧ W v l = false) ∧ ∀ i, i ∉ l → ∃ l, C ⊆ ballUnion l ∧ W' i v l = false} =
      {v | ∃ l, C ⊆ ballUnion l ∧ W v l = false} ∩ ⋂ i, ⋂ (_ : i ∉ l), {v | ∃ l, C ⊆ ballUnion l ∧ W' i v l = false} := by
    ext v; simp
  rw [this]
  refine (room_measurable hW C).inter ?_
  exact .iInter fun i => .iInter fun _ => room_measurable (hW' i) C

/-- Piece number i of the chart with its star. -/
def pieceRegion (c : FiniteChartCode) (i : ℕ) (x : PalmSample) (P : ℝ) (m : MosaicMarks) :
    Set (ST1.FlagSphere (ST1.representative x.2.1.1.1).1.val) :=
  (((finiteMosaicPieces x P c.key.requests m)[i]?).map fun p => p.cell ∪ p.star).getD ∅

/-- `PiecesNear` reads one closed set for each piece of the chart which is not in the block (K45). -/
theorem piecesNear_iff (g : ReadChart) (x : RawSurfaceData Ω) (c : FiniteChartCode)
    (b : Fin c.blocks) (K : Set ℂ) (hK : IsCompact K) (z : Ω × MosaicMarks) :
    PiecesNear g x c b K z ↔ ∀ i, i ∉ c.groups.getD b.val [] →
      ∃ l, (IGBlueprint.pt '' K : Set ST1.Sphere) ⊆ ballUnion l ∧
        gaugeRead g ((x.sphere z.1).1,placesOf (spatialUpperLimit fun j =>
          x.primary.placement z.1 j '' pieceRegion c i (x.primary.finite j z.1) (x.primary.scale j) z.2)) l = false := by
  have key : ∀ i, (∃ U, IsOpen U ∧ (IGBlueprint.pt '' K : Set ST1.Sphere) ⊆ U ∧
      ∀ᶠ j in atTop, ¬ ((gaugePlacement g x z.1 j '' pieceRegion c i (x.primary.finite j z.1)
        (x.primary.scale j) z.2) ∩ U).Nonempty) ↔ _ := fun i =>
    room_reading g x z.1 K hK fun j => pieceRegion c i (x.primary.finite j z.1) (x.primary.scale j) z.2
  refine Iff.trans ?_ (forall₂_congr fun i _ => key i)
  constructor
  · rintro ⟨O,hO,hKO,h⟩ i hi
    refine ⟨IGBlueprint.pt '' O,OnePoint.isOpenEmbedding_coe.isOpenMap O hO,image_mono hKO,?_⟩
    filter_upwards [h] with j hj hne
    cases hp : (finiteMosaicPieces (x.primary.finite j z.1) (x.primary.scale j) c.key.requests z.2)[i]? with
    | none => simp [pieceRegion, hp] at hne
    | some p =>
      rw [pieceRegion, hp] at hne
      exact hi (hj i p hp hne)
  · intro h
    have h' : ∀ i, ∃ U : Set ST1.Sphere, IsOpen U ∧ (IGBlueprint.pt '' K : Set ST1.Sphere) ⊆ U ∧
        ∀ᶠ j in atTop, i ∉ c.groups.getD b.val [] → ¬ ((gaugePlacement g x z.1 j '' pieceRegion c i
          (x.primary.finite j z.1) (x.primary.scale j) z.2) ∩ U).Nonempty := fun i => by
      by_cases hi : i ∈ c.groups.getD b.val []
      · exact ⟨univ,isOpen_univ,subset_univ _,Eventually.of_forall fun _ h => (h hi).elim⟩
      · obtain ⟨U,h1,h2,h3⟩ := h i hi
        exact ⟨U,h1,h2,h3.mono fun _ h _ => h⟩
    choose U hU hKU hj using h'
    let N := (mosaicRequests c.key.requests).length
    refine ⟨IGBlueprint.pt ⁻¹' ⋂ i ∈ Finset.range N, U i,
      (isOpen_biInter_finset fun i _ => hU i).preimage OnePoint.continuous_coe,
      image_subset_iff.1 (subset_iInter₂ fun i _ => hKU i),?_⟩
    filter_upwards [(Finset.eventually_all (Finset.range N)).2 fun i _ => hj i] with j hj i p hp hne
    have hN : i < N := by
      have := (List.getElem?_eq_some_iff.1 hp).1
      simpa [finiteMosaicPieces] using this
    by_contra hi
    refine hj i (Finset.mem_range.2 hN) hi ?_
    rw [pieceRegion, hp]
    refine hne.mono (inter_subset_inter_right _ ?_)
    rintro _ ⟨w,hw,rfl⟩
    exact mem_iInter₂.1 hw i (Finset.mem_range.2 hN)

/-- The block protects K exactly if the limit places of the uncovered flags leave room, and those of every piece outside
of the block, with its star, too. -/
theorem protects_iff (g : ReadChart) (x : RawSurfaceData Ω) (c : FiniteChartCode)
    (b : Fin c.blocks) (K : Set ℂ) (hK : IsCompact K) (z : Ω × MosaicMarks) :
    BlockProtects g x c b K z ↔ (∃ l, (IGBlueprint.pt '' K : Set ST1.Sphere) ⊆ ballUnion l ∧
      gaugeRead g ((x.sphere z.1).1,placesOf (spatialUpperLimit fun j =>
        x.primary.placement z.1 j '' uncovered c b (x.primary.finite j z.1)
          (x.primary.scale j) z.2)) l = false) ∧
      ∀ i, i ∉ c.groups.getD b.val [] → ∃ l, (IGBlueprint.pt '' K : Set ST1.Sphere) ⊆ ballUnion l ∧
        gaugeRead g ((x.sphere z.1).1,placesOf (spatialUpperLimit fun j =>
          x.primary.placement z.1 j '' pieceRegion c i (x.primary.finite j z.1) (x.primary.scale j) z.2)) l = false := by
  rw [protects_iff_open, covers_iff g x c b K hK, piecesNear_iff g x c b K hK]

end CriticalFK.P591
#print axioms CriticalFK.P591.protects_iff
#print axioms CriticalFK.P591.gaugeRead_eq
#print axioms CriticalFK.P591.gaugeRead_measurable
