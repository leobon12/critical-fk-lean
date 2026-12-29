import CriticalFK.P1866
import CriticalFK.P1867
import CriticalFK.P1472Places
import CriticalFK.P538Stars
import CriticalFK.P1823Close
import CriticalFK.P1621Plan
import CriticalFK.P591Plan

/-! K14: **the places of every piece of a chart with its star are read from the input** (`P591.pieceRegion`), also of the pieces which belong to no block. Since
K45 `I01.BlockProtects` has the clause `PiecesNear`, which reads them. The lemmas of P1866 and P1867 about one sample speak about the
number i of a piece, not about its block; here they are put together for the whole piece (part between the fractions 0 and 1), and the star is taken away
with the mesh of the flags. Results: `P599.Gap8`, `P591.Gap7`, `P1621.Gap7`. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.K14
open I01 P1823 P599 P1159
open P591 (placesOf)
open P1819 (Fine)
open P701 (treeView)

/-! ### A whole piece is its part between 0 and 1 -/

theorem slice_full {n : ℕ+} {M : ST1.Decorated n} (r : RingPanel M) (lo hi : ℕ) : r.slice lo (lo + (hi - lo)) = r.slice lo hi := by
  have : r.sliceFlags lo (lo + (hi - lo)) = r.sliceFlags lo hi := by
    ext t
    refine exists_congr fun i => and_congr_right fun h1 => and_congr_left fun _ => ?_
    omega
  unfold RingPanel.slice
  rw [this]

theorem part_full {x : PalmSample} (p : MosaicPiece x) : p.part 0 1 = p.cell := by
  obtain ⟨q, first, last, before, after, events, o1, o2⟩ := p
  cases q with
  | sweep a t u =>
    have e1 : ⌊((0 : ℚ) : ℝ) * (events.length : ℝ)⌋₊ = 0 := by simp
    have e2 : ⌊((1 : ℚ) : ℝ) * (events.length : ℝ)⌋₊ = events.length := by simp
    change (⟨.sweep a t u, first, last, MosaicPiece.eventBefore ⟨.sweep a t u, first, last, before, after, events, o1, o2⟩
      ⌊((0 : ℚ) : ℝ) * (events.length : ℝ)⌋₊, after, (events.drop ⌊((0 : ℚ) : ℝ) * (events.length : ℝ)⌋₊).take
        (⌊((1 : ℚ) : ℝ) * (events.length : ℝ)⌋₊ - ⌊((0 : ℚ) : ℝ) * (events.length : ℝ)⌋₊), o1, o2⟩ : MosaicPiece x).cell = _
    rw [e1, e2, List.drop_zero, Nat.sub_zero, List.take_length]
    rfl
  | _ => simp [MosaicPiece.part, MosaicPiece.cell, MosaicPiece.panel, slice_full]

/-- Cell of the piece number i, without its star. -/
def whole (c : FiniteChartCode) (i : ℕ) : P599.FlagSets := fun x P m =>
  (((finiteMosaicPieces x P c.key.requests m)[i]?).map (·.cell)).getD ∅

theorem whole_eq {c : FiniteChartCode} {i : ℕ} {r} (h : (mosaicRequests c.key.requests)[i]? = some r) (x : PalmSample) (P : ℝ) (m : MosaicMarks) :
    whole c i x P m = (readMosaicPiece x P (mosaicRequests c.key.requests) m i r).part 0 1 := by
  rw [part_full, whole, P1179.pieces_get h]; rfl

/-! ### The shape of a piece -/

/-- A piece which is no ring settles at every sharp sample, or it is empty. -/
theorem piece_cases {c : FiniteChartCode} {i : ℕ} {r} (h2 : (mosaicRequests c.key.requests)[i]? = some r) (h4 : isRing r = false) :
    (∀ᶠ P : ℝ in atTop, ∀ x m, whole c i x P m = ∅) ∨ ∃ (κ : ℕ) (n : S12.Address) (u w : ℚ),
      ∀ (Ω : Type) [MeasurableSpace Ω] (p : PrimaryData Ω) (ω : Ω) (m : MosaicMarks), P1866.Sharp c p ω m →
        P1866.Settles c p ω m i κ n u w fun j => whole c i (p.finite j ω) (p.scale j) m := by
  simp only [whole_eq h2]
  cases r with
  | fresh a => exact .inl (.of_forall fun P x m => rfl)
  | sweep a y z => exact .inr ⟨1, a, _, _, fun Ω _ p ω m g => P1866.sweep_settles g h2 (s := 0) (w := 1) (by norm_num)⟩
  | bridge a ε => exact .inr ⟨3, a, 0, 0, fun Ω _ p ω m g => P1866.bridge_settles g h2 0 1⟩
  | terminal a y => exact .inr ⟨2, a, 0, 0, fun Ω _ p ω m g => P1866.terminal_settles g h2 0 1⟩
  | face a ε | chunk a ε y z | central y z => simp [isRing] at h4

/-- **One Borel function for the shape of the piece i**, for all extractions with a tree law below ν. -/
theorem shape_below (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) (h : CriticalFK.P1823.Gap3) (c : FiniteChartCode) (i : ℕ)
    (ν : Measure S12.PrimaryInput) [IsFiniteMeasure ν] (hν : ∀ᵐ t ∂ν, Fine t) :
    ∃ g : S12.PrimaryInput × MosaicMarks → Shape, Measurable g ∧ ∀ (κ : SurfaceKind) (Ω : Type) [MeasurableSpace Ω] (p : PrimaryData Ω),
      IsMarked κ p → p.law.map (fun ω => (p.limit ω).tree) ≪ ν → ∀ᵐ z ∂allChartMeasure p c,
        Follows p z.1 (fun j => whole c i (p.finite j z.1) (p.scale j) z.2) (g ((p.limit z.1).tree, z.2)) := by
  have empty (h0 : ∀ᶠ P : ℝ in atTop, ∀ x m, whole c i x P m = ∅) : ∃ g : S12.PrimaryInput × MosaicMarks → Shape, Measurable g ∧
      ∀ (κ : SurfaceKind) (Ω : Type) [MeasurableSpace Ω] (p : PrimaryData Ω),
        IsMarked κ p → p.law.map (fun ω => (p.limit ω).tree) ≪ ν → ∀ᵐ z ∂allChartMeasure p c,
          Follows p z.1 (fun j => whole c i (p.finite j z.1) (p.scale j) z.2) (g ((p.limit z.1).tree, z.2)) := by
    refine ⟨fun _ => (0, [], 0, 0), measurable_const, fun κ Ω _ p hp _ => .of_forall fun z => ?_⟩
    obtain ⟨X, -, -⟩ := P1468.kind_ae h1 h3 hp
    exact (X.scale.eventually h0).mono fun j hj => hj _ _
  cases hr : (mosaicRequests c.key.requests)[i]? with
  | none => exact empty (.of_forall fun P x m => by simp [whole, finiteMosaicPieces, hr])
  | some r =>
    cases hq : isRing r with
    | true =>
      obtain ⟨Φ, hΦ, hl⟩ := P1866.limit_below h1 h3 c ν hν (P1867.codeOf i r) (P1867.codeOf_measurable i r) MeasurableSet.univ
        fun P x t m T _ _ => P1867.code_track hr hq P x t m T
      refine ⟨_, P1867.shape_measurable r 0 1 hΦ, fun κ Ω _ p hp hac => ?_⟩
      filter_upwards [hl κ Ω p hp hac (.of_forall fun _ => mem_univ _), P1867.real_ae h1 h3 hp c, ae_restrict_of_ae (P1867.good_ae h1 h3 hp)]
        with z ⟨_, _, _, a1⟩ a2 ⟨a3, a4, a5⟩
      simp only [whole_eq hr]
      exact P1867.one_piece a3 a4 a5 a2 hr hq a1 0 1
    | false =>
      rcases piece_cases hr hq with h0 | ⟨κ₀, n, u, w, H⟩
      · exact empty h0
      · obtain ⟨Φ, hΦ, hl⟩ := P1866.limit_below h1 h3 c ν hν (P1866.reading c i n u w) (P1866.reading_measurable c i n u w) P1866.clean_measurable
          fun P x t m T hf hG => by
            obtain ⟨y, hy, -⟩ := H Unit _ () m (P1866.sharp_of T hf hG fun j => (T.place j).some)
            exact ⟨y, hy⟩
        refine ⟨fun q => P1866.shapeOf κ₀ (Φ q), (P1866.shapeOf_measurable κ₀).comp hΦ, fun κ Ω _ p hp hac => ?_⟩
        filter_upwards [hl κ Ω p hp hac (P1866.clean_ae h1 h3 h hp)] with z ⟨T, hf, hG, ht⟩
        obtain ⟨y, hy, hF⟩ := H Unit _ () z.2 (P1866.sharp_of T hf hG (p.placement z.1))
        have e : y = Φ ((p.limit z.1).tree, z.2) := tendsto_nhds_unique hy ht
        rw [e] at hF
        exact hF

/-! ### The star -/

theorem upper_near {A B : ℕ → Set ST1.Sphere} (hAB : ∀ j, A j ⊆ B j)
    (hBA : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ z ∈ B j, ∃ w ∈ A j, dist z w < ε) : spatialUpperLimit B = spatialUpperLimit A := by
  refine Subset.antisymm (fun z hz => mem_iInter.2 fun k => Metric.mem_closure_iff.2 fun ε hε => ?_)
    (iInter_mono fun k => closure_mono (iUnion₂_mono fun j _ => hAB j))
  obtain ⟨K, hK⟩ := eventually_atTop.1 (hBA (ε / 2) (half_pos hε))
  obtain ⟨y, hy, h1⟩ := Metric.mem_closure_iff.1 (mem_iInter.1 hz (max k K)) (ε / 2) (half_pos hε)
  obtain ⟨j, hj, hy⟩ := mem_iUnion₂.1 hy
  obtain ⟨w, hw, h2⟩ := hK j ((le_max_right _ _).trans hj) y hy
  exact ⟨w, mem_iUnion₂.2 ⟨j, (le_max_left _ _).trans hj, hw⟩, by linarith [dist_triangle z y w]⟩

/-- The star has the same limit as the cell. -/
theorem star_limit {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω}
    (hf : S09.placedFlagMesh (fun j => ⟨ST4.size (p.finite j ω).1, (p.finite j ω).2.1.1⟩) (p.placement ω)) (c : FiniteChartCode) (i : ℕ) (m : MosaicMarks) :
    spatialUpperLimit (fun j => p.placement ω j '' P591.pieceRegion c i (p.finite j ω) (p.scale j) m) =
      spatialUpperLimit fun j => p.placement ω j '' whole c i (p.finite j ω) (p.scale j) m := by
  refine upper_near (fun j => image_mono ?_) fun ε hε => ?_
  · unfold whole P591.pieceRegion
    cases (finiteMosaicPieces (p.finite j ω) (p.scale j) c.key.requests m)[i]? with
    | none => exact Subset.rfl
    | some a => exact subset_union_left
  · filter_upwards [hf ε hε] with j hj
    rintro _ ⟨q, hq, rfl⟩
    unfold P591.pieceRegion at hq
    unfold whole
    cases hp : (finiteMosaicPieces (p.finite j ω) (p.scale j) c.key.requests m)[i]? with
    | none => simp [hp] at hq
    | some a =>
      simp only [hp, Option.map_some, Option.getD_some] at hq ⊢
      rcases hq with hq | hq
      · exact ⟨_, ⟨q, hq, rfl⟩, by simpa using hε⟩
      · obtain ⟨t, ⟨d, hd⟩, ⟨s, rfl⟩⟩ := mem_iUnion₂.mp hq
        exact ⟨_, ⟨_, hd, rfl⟩, hj t s (ST1.triangleCorner d)⟩

theorem mesh_ae {κ : SurfaceKind} {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} (hp : IsMarked κ p) : ∀ᵐ ω ∂p.law,
    S09.placedFlagMesh (fun j => ⟨ST4.size (p.finite j ω).1, (p.finite j ω).2.1.1⟩) (p.placement ω) := by
  have h : PrimaryCellComparison p := by
    cases κ with
    | free => exact hp.1.2.2.2.2.2.2.1
    | unit n => exact hp.1.2.2.2.2.2.2.2.1
  exact h.mono fun ω h => h.2

/-! ### Places -/

variable (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) (hT : CriticalFK.S02.T1_1)
  (hC : CriticalFK.S02.CLE4SphereLaw) (h9 : CriticalFK.S08.P5_9)

include h1 h3 hT hC h9 in
theorem limits {κ : SurfaceKind} {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω} (hx : IsSurface κ x) :
    ∀ᵐ ω ∂x.primary.law, ∀ (A : Parts x.primary ω) (q : Shape), Follows x.primary ω A q →
      spatialUpperLimit (fun j => gaugePlacement .marks x ω j '' A j) = shapeSet (treeView x ω) q :=
  limits_ae hC (P1842.Gap1_of hC h9) (P1843.Gap2_of h1 h3 hT hC h9) (P1847.Gap6_of h1 h3) (P1848.Gap7_of h1 h3) hx

include h1 h3 hT hC h9 in
/-- Shape of the piece at a sample, then the limit of the piece with its star in the chart `marks`. -/
theorem region_ae {κ : SurfaceKind} {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω} (hx : IsSurface κ x) {c : FiniteChartCode} {i : ℕ}
    {g : S12.PrimaryInput × MosaicMarks → Shape} (H : ∀ᵐ z ∂allChartMeasure x.primary c,
      Follows x.primary z.1 (fun j => whole c i (x.primary.finite j z.1) (x.primary.scale j) z.2) (g ((x.primary.limit z.1).tree, z.2))) :
    ∀ᵐ z ∂allChartMeasure x.primary c, spatialUpperLimit (fun j => gaugePlacement .marks x z.1 j ''
      P591.pieceRegion c i (x.primary.finite j z.1) (x.primary.scale j) z.2) = shapeSet (treeView x z.1) (g ((x.primary.limit z.1).tree, z.2)) := by
  have := P599.Cut.markLaw_sfinite
  filter_upwards [H, (P1621.charts_ac x c).ae_le (Measure.quasiMeasurePreserving_fst.ae (limits h1 h3 hT hC h9 hx)),
    (P1621.charts_ac x c).ae_le (Measure.quasiMeasurePreserving_fst.ae (mesh_ae (marked_of_surface κ x hx)))] with z e1 e2 e3
  rw [← e2 _ _ e1, P591.gaugePlacement_image, P591.gaugePlacement_image, star_limit e3]

include h1 h3 hT hC h9 in
/-- **The places of the piece i with its star**, one Borel function for all surfaces of one kind; for every code. -/
theorem shared_places (κ : SurfaceKind) (c : FiniteChartCode) (i : ℕ) : SharedPlaces κ c fun x P m => P591.pieceRegion c i x P m := by
  by_cases hex : ∃ (Ω : Type) (_ : MeasurableSpace Ω) (x : RawSurfaceData Ω), IsSurface κ x
  · obtain ⟨ν, _, hν⟩ := P1468.tree_law h1 h3 κ
    obtain ⟨Ω₀, _, x₀, hx₀⟩ := hex
    have hp₀ := marked_of_surface κ x₀ hx₀
    obtain ⟨g, hg, H⟩ := shape_below h1 h3 (P1844.Gap3_of h1 h3) c i ν (by rw [← hν Ω₀ x₀.primary hp₀]; exact P1866.fine_tree h1 h3 hp₀)
    refine ⟨fun v => P1472.backRead .marks (v.1.2.1.1.1,placesOf (shapeSet (P1472.inputView v.1) (g (treeMarks v)))), ?_, fun Ω _ x hx => ?_⟩
    · exact (P1472.backRead_measurable .marks).comp (inputSphere_measurable.prodMk (places_measurable.comp
        ((P1472.inputView_measurable.comp measurable_fst).prodMk (hg.comp treeMarks_measurable))))
    · have hp := marked_of_surface κ x hx
      filter_upwards [region_ae h1 h3 hT hC h9 hx (H κ Ω x.primary hp (by rw [hν Ω x.primary hp]))] with z e3
      rw [P591.gaugePlacement_image, P1472.shapeSet_view] at e3
      have e4 := P1472.backRead_eq .marks (x.sphere z.1).1 (spatialUpperLimit fun j => x.primary.placement z.1 j ''
        P591.pieceRegion c i (x.primary.finite j z.1) (x.primary.scale j) z.2)
      rw [e3] at e4
      exact e4.symm
  · exact ⟨fun _ _ => false, measurable_const, fun Ω _ x hx => absurd ⟨Ω, _, x, hx⟩ hex⟩

include h1 h3 hT hC h9 in
/-- **`P599.Gap8`.** -/
theorem P599Gap8 : CriticalFK.P599.Gap8 := fun κ c _ i => shared_places h1 h3 hT hC h9 κ c i

include h1 h3 hT hC h9 in
/-- **`P591.Gap7`.** -/
theorem P591Gap7 : CriticalFK.P591.Gap7 := fun κ Ω _ x hx c i => by
  obtain ⟨W, hW, H⟩ := shared_places h1 h3 hT hC h9 κ c i
  exact ⟨W, hW, H Ω x hx⟩

include h1 h3 hT hC h9 in
/-- **`P1621.Gap7`**: one Borel function for a pair of surfaces. -/
theorem P1621Gap7 : CriticalFK.P1621.Gap7 := by
  intro c _ i κ κ' Ω Ω' _ _ x y T T' F F' L N hx hy _
  have px := marked_of_surface κ x hx.1
  have py := marked_of_surface κ' y hy.1
  have := (P1468.marked_tree px).1
  have := (P1468.marked_tree py).1
  obtain ⟨g, hg, H⟩ := shape_below h1 h3 (P1844.Gap3_of h1 h3) c i
    (x.primary.law.map (fun ω => (x.primary.limit ω).tree) + y.primary.law.map fun ω => (y.primary.limit ω).tree)
    (ae_add_measure_iff.2 ⟨P1866.fine_tree h1 h3 px, P1866.fine_tree h1 h3 py⟩)
  refine ⟨fun v => placesOf (shapeSet v.1 (g (P1621.treeOf v))), places_measurable.comp (measurable_fst.prodMk (hg.comp P1621.treeOf_measurable)), ?_, ?_⟩
  · filter_upwards [region_ae h1 h3 hT hC h9 hx.1 (H κ Ω x.primary px (Measure.absolutelyContinuous_of_le (Measure.le_add_right le_rfl)))] with z e
    exact congrArg placesOf e
  · filter_upwards [region_ae h1 h3 hT hC h9 hy.1 (H κ' Ω' y.primary py (Measure.absolutelyContinuous_of_le (Measure.le_add_left le_rfl)))] with z e
    exact congrArg placesOf e

end CriticalFK.K14
#print axioms CriticalFK.K14.P599Gap8
#print axioms CriticalFK.K14.P591Gap7
#print axioms CriticalFK.K14.P1621Gap7
