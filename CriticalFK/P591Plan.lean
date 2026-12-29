import CriticalFK.P591Cut
import CriticalFK.P591Reading
import CriticalFK.I01StatementsActualSpatial

/-! PLAN for `I01.ChartsFromInput`. `ChartsFromInput_plan` proves the constant of the statement file from the gaps.
Proved here: the cut is identified by the stable limits (`cut_eq`); the change of chart
(`gaugeRead_eq`); `BlockProtects` reads one closed set (`protects_iff`). -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal
namespace CriticalFK.P591
open I01

/-- The primary clauses of a surface, for the free pair and for exact sizes. -/
def IsMarked {Ω : Type} [MeasurableSpace Ω] : SurfaceKind → PrimaryData Ω → Prop
  | .free, p => IsMarkedPrimaryExtraction p
  | .unit n, p => IsUnitPrimaryExtraction n p ∧ HasMosaicLimits p

/-- The places of the limit of the finite sets A are a Borel function of X and the marks. -/
def ReadsPlaces {Ω : Type} [MeasurableSpace Ω] (x : RawSurfaceData Ω) (c : FiniteChartCode)
    (A : (z : Ω × MosaicMarks) → (j : ℕ) →
      Set (ST1.FlagSphere (ST1.representative (x.primary.finite j z.1).2.1.1.1).1.val)) : Prop :=
  ∃ W : SurfaceInput × MosaicMarks → ℕ → Bool, Measurable W ∧
    ∀ᵐ z ∂allChartMeasure x.primary c,
      placesOf (spatialUpperLimit fun j => x.primary.placement z.1 j '' A z j) = W (markedInput x z)

/-- The axes. For almost every sample and marks of the chart, the first coordinates over P, the durations
over the peeling time and the increment paths of the sweeps converge, to a Borel function of the limit tree and
the marks. Idea: `PrimaryLabels` gives convergence of the whole nodes; the step of a mark is a fixed fraction of
the peeling time, which is almost surely no jump time; the jump of a given rank above a rational cutoff converges
(no jump size equals the cutoff); a stopped path converges at a time without jump, or just before / after a
designated jump. The Borel function is read from the node paths. Paths beyond the last sweep are constant.
Use P505*, P551*, S08.P5_11, S12.D7_1_cylinders, `requestStep`, `jumpIndices`. -/
def Gap1 : Prop :=
  ∀ (κ : SurfaceKind) (Ω : Type) [MeasurableSpace Ω] (p : PrimaryData Ω), IsMarked κ p →
    ∀ c : FiniteChartCode, ∃ A : S12.PrimaryInput × MosaicMarks → ChartScales, Measurable A ∧
      ∀ᵐ z ∂allChartMeasure p c, Tendsto
        (fun j => finiteScales c (p.finite j z.1) (p.scale j) z.2) atTop
        (𝓝 (A ((p.limit z.1).tree,z.2)))

/-- The entries of the corrected cut `P591.finiteChartCut'`: modes and continuation
trees converge to a Borel function of the limit tree and the marks. Idea: an attached disk of a sweep is a child
of the caller, so its tree is `P560.subtree` of the finite tree (`P560.subtree_finitePrimary`), and its rank is
constant from some size on (sizes of the jumps of the sweeps are distinct). A stopped caller continues the same
route: its path is the rest of the path, its children are the later children in the same order, its labels are the
old labels moved by the running minima, its area is the area of the caller minus the areas cut off before (areas
of the small children vanish uniformly, because the limit area of a caller is the sum over its children). Use
P560Subtrees, S09.P5_17, S08.P5_11, `PrimaryLabels`. The same proof gives `TreeChartRead`. -/
def Gap2 : Prop :=
  ∀ (κ : SurfaceKind) (Ω : Type) [MeasurableSpace Ω] (p : PrimaryData Ω), IsMarked κ p →
    ∀ c : FiniteChartCode, ∃ B : S12.PrimaryInput × MosaicMarks → CutEntries c, Measurable B ∧
      ∀ᵐ z ∂allChartMeasure p c, Tendsto
        (fun j => (finiteChartCut' c (p.finite j z.1) (p.scale j) z.2).2) atTop
        (𝓝 (B ((p.limit z.1).tree,z.2)))

/-- The code. For almost every sample and marks the finite chart event is constant from some size on, and
its value is a Borel function of the limit tree and the marks. This is `ChartCodeStabilizes` (P551) for both kinds
of surfaces, together with the reading. Idea: the code records orders, coincidences and signs of finitely many
scaled numbers which converge to functions of the tree and the marks; two of them have equal limits only if they
are equal at every size (common end points), because marks, sources and jumps have no atoms. The value is the
order pattern of the limits. WARNING: `transports` and `ports` contain the inner position of a ring slice, whose
law of large numbers holds in probability only (the sizes may grow slowly). At the sample use `HasMosaicLimits`
for the slices between two marks: if the inner end point moved along a subsequence, the placed slice would contain
a further arc of the inner boundary. Use P551*, S08.P5_11, S12.D7_1. -/
def Gap3 : Prop :=
  ∀ (κ : SurfaceKind) (Ω : Type) [MeasurableSpace Ω] (p : PrimaryData Ω), IsMarked κ p →
    ∀ (c : FiniteChartCode) (bound : ℕ), ∃ S : Set (S12.PrimaryInput × MosaicMarks),
      MeasurableSet S ∧ ∀ᵐ z ∂p.law.prod mosaicMarkLaw,
        ∀ᶠ j in atTop, (z ∈ finiteChartEvent p c bound j ↔ ((p.limit z.1).tree,z.2) ∈ S)

/-- Places of the callers below the entries of a block. Idea: from some size on the caller at address a below entry
i is the caller of the primary tree at one address a' (a function of tree and marks, up to the first part of a
stopped caller). Its limit cell is the intersection over n of the closures of the unions of the given limit cells at
the descendants of a' with number at least n: `PrimaryCellComparison` gives one inclusion for every cell, and
`S12.L7_2_mesh_exact` says that all but finitely many cells are small. So the places are a Borel function of the
tree and of the places in X; the given cell at a' itself may be larger and is not used. Take only descendants which
exist in the limit tree: the given cell at an absent address is arbitrary. -/
def Gap4 : Prop :=
  ∀ (κ : SurfaceKind) (Ω : Type) [MeasurableSpace Ω] (x : RawSurfaceData Ω), IsSurface κ x →
    ∀ (c : FiniteChartCode) (b : Fin c.blocks) (i : ℕ) (a : S12.Address),
      ReadsPlaces x c fun z j =>
        refinedCell c b (x.primary.finite j z.1) (x.primary.scale j) z.2 (.inl (i,a))

/-- Places of the parts of the pieces of a block between two rational fractions. Idea: a part of a sweep is the
union of the cells cut off between two times, which are almost surely no jump times (for fractions of the time
between two designated jumps too); its limit is the closure of the limits of these cells, as in Gap4, because the
exposed triangles are small. A part of a ring is an arc of the boundary of a cell between two lengths; its points are
limits of small descendants which touch the boundary there, and the tree gives their boundary positions. Fresh
pieces are empty, a bridge is one edge, a terminal is a cell. WARNING: the inner end points of a ring part converge
in probability only by the law of large numbers; the upper limit is taken at the sample. So enclose the part between
slices with marks in small rational bands and use `HasMosaicLimits` for these requests. -/
def Gap5 : Prop :=
  ∀ (κ : SurfaceKind) (Ω : Type) [MeasurableSpace Ω] (x : RawSurfaceData Ω), IsSurface κ x →
    ∀ (c : FiniteChartCode) (b : Fin c.blocks) (k : ℕ) (s t : ℚ),
      ReadsPlaces x c fun z j =>
        refinedCell c b (x.primary.finite j z.1) (x.primary.scale j) z.2 (.inr (k,s,t))

/-- Places of the flags which block b does not cover (pieces with stars). Idea: every flag has a corner in a sweep
or a terminal of the mosaic, since the pieces cover the sphere, so late uncovered flags lie near the sweeps and
terminals outside of b. Conversely near every point of such a piece there is a loop inside it which does not touch
the boundary (loops of the limit are disjoint), so its flags are not in the stars of b. Hence the limit is the union
of the limit cells of the sweeps and terminals which are not inside b, read as in Gap4 and Gap5. Use
`SpatialComparison`, `HasMosaicLimits` (stars), S09.P5_18. -/
def Gap6 : Prop :=
  ∀ (κ : SurfaceKind) (Ω : Type) [MeasurableSpace Ω] (x : RawSurfaceData Ω), IsSurface κ x →
    ∀ (c : FiniteChartCode) (b : Fin c.blocks),
      ReadsPlaces x c fun z j =>
        uncovered c b (x.primary.finite j z.1) (x.primary.scale j) z.2

/-- Places of a piece of the chart with its star. Idea: the cell is a part of a piece as in Gap5 (s = 0, t = 1), for every piece of the chart, also outside of all blocks: a sweep is
the union of the cells cut off, a terminal is a cell, a ring part is an arc of the boundary of a cell, a bridge is one edge, a fresh piece is
empty. The star adds flags which touch the cell; the edges are short in the limit, so it has the same places. `HasMosaicLimits` speaks about
exactly these cells and stars. -/
def Gap7 : Prop :=
  ∀ (κ : SurfaceKind) (Ω : Type) [MeasurableSpace Ω] (x : RawSurfaceData Ω), IsSurface κ x →
    ∀ (c : FiniteChartCode) (i : ℕ),
      ReadsPlaces x c fun z j =>
        pieceRegion c i (x.primary.finite j z.1) (x.primary.scale j) z.2

theorem marked_of_surface {Ω : Type} [MeasurableSpace Ω] (κ : SurfaceKind) (x : RawSurfaceData Ω)
    (hx : IsSurface κ x) : IsMarked κ x.primary := by
  cases κ with
  | free => exact hx.1.1
  | unit n => exact ⟨hx.1,hx.2.1⟩

/-- Tree and marks inside the marked input. -/
def treeMarks (v : SurfaceInput × MosaicMarks) : S12.PrimaryInput × MosaicMarks := (v.1.1,v.2)

theorem treeMarks_measurable : Measurable treeMarks := measurable_fst.fst.prodMk measurable_snd

def inputSphere (v : SurfaceInput × MosaicMarks) : S09.SphereSample := v.1.2.1.1.1

theorem inputSphere_measurable : Measurable inputSphere := measurable_fst.snd.fst.fst.fst

theorem ChartsFromInput'_plan (g1 : Gap1) (g2 : Gap2) (g3 : Gap3) (g4 : Gap4) (g5 : Gap5) (g6 : Gap6) (g7 : Gap7)
    (h1 : ChartCutBorel') (h2 : I01.BlockReadoutBorel) : ChartsFromInput' := by
  intro κ Ω _ x T F L hb c _
  have hx := hb.1
  have hp := marked_of_surface κ x hx
  refine ⟨?_,?_,fun g _ b => ⟨?_,fun K hK => ?_⟩⟩
  · choose S hS he using g3 κ Ω x.primary hp c
    refine ⟨⋃ n, treeMarks ⁻¹' S n,.iUnion fun n => treeMarks_measurable (hS n),?_⟩
    filter_upwards [ae_all_iff.2 he] with z hz
    rw [mem_iUnion]
    refine exists_congr fun n => ⟨fun h => ?_,fun h => ?_⟩
    · obtain ⟨j,hj,hj'⟩ := ((show ∀ᶠ j in atTop, z ∈ finiteChartEvent x.primary c n j from h).and
        (hz n)).exists
      exact hj'.1 hj
    · exact (hz n).mono fun j hj => hj.2 h
  · obtain ⟨A,hA,hAl⟩ := g1 κ Ω x.primary hp c
    obtain ⟨B,hB,hBl⟩ := g2 κ Ω x.primary hp c
    refine ⟨fun v => (A (treeMarks v),B (treeMarks v)),
      (hA.comp treeMarks_measurable).prodMk (hB.comp treeMarks_measurable),?_⟩
    refine cut_eq h1 h2 hb c _
      ((hA.comp treeMarks_measurable).prodMk (hB.comp treeMarks_measurable)) ?_
    filter_upwards [hAl,hBl] with z hz hz'
    exact hz.prodMk_nhds hz'
  · have hr (r : ℕ) : ReadsPlaces x c fun z j =>
        refinedCell c b (x.primary.finite j z.1) (x.primary.scale j) z.2 (refineCode r) := by
      rcases refineCode r with ⟨i,a⟩ | ⟨k,s,t⟩
      · exact g4 κ Ω x hx c b i a
      · exact g5 κ Ω x hx c b k s t
    choose W hW he using hr
    refine ⟨fun v r => gaugeRead g (inputSphere v,W r v),measurable_pi_iff.2 fun r =>
      (gaugeRead_measurable g).comp (inputSphere_measurable.prodMk (hW r)),?_⟩
    filter_upwards [ae_all_iff.2 he] with z hz
    funext r
    change placesOf (spatialUpperLimit fun j => gaugePlacement g x z.1 j ''
      refinedCell c b (x.primary.finite j z.1) (x.primary.scale j) z.2 (refineCode r)) = _
    rw [gaugePlacement_image,gaugeRead_eq,hz r]
    rfl
  · obtain ⟨W,hW,he⟩ := g6 κ Ω x hx c b
    choose W' hW' he' using g7 κ Ω x hx c
    refine ⟨_,protects_measurable ((gaugeRead_measurable g).comp (inputSphere_measurable.prodMk hW))
      (fun i => (gaugeRead_measurable g).comp (inputSphere_measurable.prodMk (hW' i))) (IGBlueprint.pt '' K)
      (c.groups.getD b.val []),?_⟩
    filter_upwards [he,ae_all_iff.2 he'] with z hz hz'
    rw [protects_iff g x c b K hK z,hz]
    simp only [hz']
    rfl

/-- The constant of the statement file after the correction; `hr` is `rfl` for the installed text. -/
theorem ChartsFromInput_of_repair (hr : @finiteChartCut = @finiteChartCut') (g1 : Gap1) (g2 : Gap2)
    (g3 : Gap3) (g4 : Gap4) (g5 : Gap5) (g6 : Gap6) (g7 : Gap7) (h1 : I01.ChartCutBorel)
    (h2 : I01.BlockReadoutBorel) : I01.ChartsFromInput := by
  have h : ChartsWith finiteChartCut := by
    rw [show (finiteChartCut : CutReader) = finiteChartCut' from hr]
    refine ChartsFromInput'_plan g1 g2 g3 g4 g5 g6 g7 ?_ h2
    have h1' : CutBorelWith finiteChartCut := h1
    rwa [show (finiteChartCut : CutReader) = finiteChartCut' from hr] at h1'
  exact h

theorem ChartsFromInput_plan (g1 : Gap1) (g2 : Gap2) (g3 : Gap3) (g4 : Gap4) (g5 : Gap5) (g6 : Gap6) (g7 : Gap7)
    (h1 : CriticalFK.I01.ChartCutBorel) (h2 : CriticalFK.I01.BlockReadoutBorel) :
    CriticalFK.I01.ChartsFromInput :=
  ChartsFromInput_of_repair rfl g1 g2 g3 g4 g5 g6 g7 h1 h2

end CriticalFK.P591
#print axioms CriticalFK.P591.ChartsFromInput'_plan
#print axioms CriticalFK.P591.ChartsFromInput_plan
