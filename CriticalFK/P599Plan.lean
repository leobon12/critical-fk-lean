import CriticalFK.P599Cut
import CriticalFK.P591Reading
import CriticalFK.P599Catalogue
import CriticalFK.P599Family
import CriticalFK.P1599Exists

/-! PLAN for `I01.SurfaceFamilyExists` and `I01.T7_24_family_actual`. Both are proved from two repaired inputs: `SharedExtraction` (Gap7) and `SharedCharts` (Gap1 to Gap6, Gap8).
Gap1 to Gap6 are the gaps of P591 with the Borel functions chosen BEFORE the surface and with the cut of
the file `I01DefsChartCuts` as it is now; they imply `I01.ChartsFromInput` as well (`ChartsFromInput_plan`). -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical ENNReal
namespace CriticalFK.P599
open I01
open P591 (placesOf uncovered CutEntries)

/-- The primary clauses of a surface, for the free pair and for exact sizes. -/
def IsMarked {Ω : Type} [MeasurableSpace Ω] : SurfaceKind → PrimaryData Ω → Prop
  | .free, p => IsMarkedPrimaryExtraction p
  | .unit n, p => IsUnitPrimaryExtraction n p ∧ HasMosaicLimits p

/-- Finite sets of flags which one can form from a map, its perimeter and the marks. -/
abbrev FlagSets := (x : PalmSample) → ℝ → MosaicMarks → Set (ST1.FlagSphere (ST1.representative x.2.1.1.1).1.val)

/-- One Borel function of X and the marks gives the places of the limit of the sets A, for all surfaces. -/
def SharedPlaces (κ : SurfaceKind) (c : FiniteChartCode) (A : FlagSets) : Prop :=
  ∃ W : SurfaceInput × MosaicMarks → ℕ → Bool, Measurable W ∧
    ∀ (Ω : Type) [MeasurableSpace Ω] (x : RawSurfaceData Ω), IsSurface κ x →
      ∀ᵐ z ∂allChartMeasure x.primary c,
        placesOf (spatialUpperLimit fun j => x.primary.placement z.1 j ''
          A (x.primary.finite j z.1) (x.primary.scale j) z.2) = W (markedInput x z)

/-- The axes: first coordinates over P, durations over the peeling time and increment paths converge, to one
Borel function of the limit tree and the marks, the same for all extractions. Idea: `PrimaryLabels` gives
convergence of whole nodes; the step of a mark is a fixed fraction of the peeling time, almost surely no jump time;
the jump of given rank above a rational cutoff converges, since no jump equals the cutoff; a stopped path
converges at a time without jump, or just before or after a designated jump. Write the function first, as a formula
in the node paths; then no choice depends on the surface. Use P505*, P551*, P1153.stabilize, S08.P5_11,
S12.D7_1_cylinders, `requestStep`, `jumpIndices`. -/
def Gap1 : Prop :=
  ∀ (κ : SurfaceKind) (c : FiniteChartCode), c.Separable →
    ∃ A : S12.PrimaryInput × MosaicMarks → ChartScales, Measurable A ∧
      ∀ (Ω : Type) [MeasurableSpace Ω] (p : PrimaryData Ω), IsMarked κ p →
        ∀ᵐ z ∂allChartMeasure p c, Tendsto
          (fun j => finiteScales c (p.finite j z.1) (p.scale j) z.2) atTop
          (𝓝 (A ((p.limit z.1).tree,z.2)))

/-- The entries of the cut: modes and continuation trees converge to one Borel function of the limit tree and the
marks. Idea: an attached disk of a sweep is a child of its caller, so its tree is `P560.subtree` of the finite tree
(`P560.subtree_finitePrimary`), and its rank is constant from some size on. `mosaicCaller` selects children in the
order of time: translate to the rank by perimeter with the jump times of the node path. A stopped caller continues the
same route: its path is the rest of the path, its children are the later children, its area is the area of the caller
minus the areas cut off before. Its two sign bits are those of the stopped caller (`cutSign`). Use P560Subtrees,
P1153, S09.P5_17, S08.P5_11, `PrimaryLabels`. -/
def Gap2 : Prop :=
  ∀ (κ : SurfaceKind) (c : FiniteChartCode), c.Separable →
    ∃ B : S12.PrimaryInput × MosaicMarks → CutEntries c, Measurable B ∧
      ∀ (Ω : Type) [MeasurableSpace Ω] (p : PrimaryData Ω), IsMarked κ p →
        ∀ᵐ z ∂allChartMeasure p c, Tendsto
          (fun j => (finiteChartCut c (p.finite j z.1) (p.scale j) z.2).2) atTop
          (𝓝 (B ((p.limit z.1).tree,z.2)))

/-- The code: for almost every sample and marks the finite chart event is constant from some size on, and its value
is read from the limit tree and the marks by one Borel set. Idea: the code records orders, coincidences and signs
of finitely many scaled numbers with limits in tree and marks; two of them have equal limits only if they are equal
at every size, because marks, sources and jumps have no atoms. The value is the order pattern of the limits.
WARNING: `transports` and `ports` contain the inner end of a ring slice, whose law of large numbers holds in
probability only; at the sample use `HasMosaicLimits` for the slices between two marks. This is
`ChartCodeStabilizes` (P551) with the reading. Use P551*, S08.P5_11, S12.D7_1. -/
def Gap3 : Prop :=
  ∀ (κ : SurfaceKind) (c : FiniteChartCode), c.Separable → ∀ bound : ℕ,
    ∃ S : Set (S12.PrimaryInput × MosaicMarks), MeasurableSet S ∧
      ∀ (Ω : Type) [MeasurableSpace Ω] (p : PrimaryData Ω), IsMarked κ p →
        ∀ᵐ z ∂p.law.prod mosaicMarkLaw,
          ∀ᶠ j in atTop, (z ∈ finiteChartEvent p c bound j ↔ ((p.limit z.1).tree,z.2) ∈ S)

/-- Places of the callers below the entries of a block. Idea: from some size on the caller at address a below entry i
is the caller of the primary tree at one address a', a function of tree and marks. Its limit cell is the intersection
over n of the closures of the unions of the given limit cells at the descendants of a' with number at least n:
`PrimaryCellComparison` gives one inclusion for every cell, `S12.L7_2_mesh_exact` says that all but finitely many
cells are small. So the places are a formula in the tree and in the places which X contains. The given cell at a'
itself may be larger and is not used; take only descendants which exist in the limit tree. -/
def Gap4 : Prop :=
  ∀ (κ : SurfaceKind) (c : FiniteChartCode), c.Separable →
    ∀ (b : Fin c.blocks) (i : ℕ) (a : S12.Address),
      SharedPlaces κ c fun x P m => refinedCell c b x P m (.inl (i,a))

/-- Places of the parts of the pieces of a block between two rational fractions. Idea: a part of a sweep is the union
of the cells cut off between two times, almost surely no jump times; its limit is the closure of the limits of these
cells, as in Gap4, because the exposed triangles are small. A part of a ring is an arc of the boundary of a cell
between two lengths; its points are limits of small descendants which touch the boundary there, and the tree gives
their boundary positions. Fresh pieces are empty, a bridge is one edge, a terminal is a cell. WARNING: the inner end
points of a ring part converge in probability only; enclose the part between slices with marks in small rational
bands and use `HasMosaicLimits` for these requests. -/
def Gap5 : Prop :=
  ∀ (κ : SurfaceKind) (c : FiniteChartCode), c.Separable →
    ∀ (b : Fin c.blocks) (k : ℕ) (s t : ℚ),
      SharedPlaces κ c fun x P m => refinedCell c b x P m (.inr (k,s,t))

/-- Places of the flags which block b does not cover (pieces with stars). Idea: every flag has a corner in a sweep or a
terminal, since the pieces cover the sphere, so late uncovered flags lie near the sweeps and terminals outside b.
Conversely near every point of such a piece there is a loop inside it which does not touch the boundary (loops of the
limit are disjoint), so its flags are not in the stars of b. Hence the limit is the union of the limit cells of the
sweeps and terminals which are not inside b, read as in Gap4 and Gap5. Use `SpatialComparison`, `HasMosaicLimits`
(stars), `P538.retainedGeometry_limits`, S09.P5_18. -/
def Gap6 : Prop :=
  ∀ (κ : SurfaceKind) (c : FiniteChartCode), c.Separable →
    ∀ b : Fin c.blocks, SharedPlaces κ c fun x P m => uncovered c b x P m

/-- Places of a piece of the chart with its star. Idea: the cell is a part of a piece as in Gap5 (s = 0, t = 1), for every piece of the chart, also outside of all blocks: a sweep is
the union of the cells cut off, a terminal is a cell, a ring part is an arc of the boundary of a cell, a bridge is one edge, a fresh piece is
empty. The star adds flags which touch the cell; the edges are short in the limit, so it has the same places. `HasMosaicLimits` speaks about
exactly these cells and stars. -/
def Gap8 : Prop :=
  ∀ (κ : SurfaceKind) (c : FiniteChartCode), c.Separable →
    ∀ i : ℕ, SharedPlaces κ c fun x P m => P591.pieceRegion c i x P m

/-- The extraction of P538 in the form which families need: one law Λ of the embedded input for all perimeters and
units, a standard Borel space, all three charts, further subsequences, first N stages kept. Idea: Λ is the law of
limit tree, sphere, height and places (S09.P5_18, S12.D7_1). Take E with law Λ first; couple stage j to E only through
a finite partition which refines slowly with j, by conditional quantile maps (martingale convergence), then readings
converge in the limsup/liminf sense along a diagonal subsequence. NOT all stages may keep their joint law with E
(`P538FixedEnvironment`). Marks of area last, as at `RawSurfaceExtractionExists`. Stages below N are independent.
The clause for all s: ask convergence of the mosaics for every request at once. `SurfaceFamilyExists` does not need this piece: `SurfaceFamilyExists_plan` uses
`P1599.Gap1`, `P1599.Gap4`, `P557.Gap2`. It is still used by P539 (standard Borel sample space). -/
def Gap7 : Prop := SharedExtraction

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

theorem SharedCharts_plan (g1 : Gap1) (g2 : Gap2) (g3 : Gap3) (g4 : Gap4) (g5 : Gap5) (g6 : Gap6) (g8 : Gap8)
    (h1 : ChartCutBorel) (h2 : BlockReadoutBorel) : SharedCharts := by
  intro κ c hc
  refine ⟨?_,?_,fun g _ b => ⟨?_,fun K hK => ?_⟩⟩
  · choose S hS he using g3 κ c hc
    refine ⟨⋃ n, treeMarks ⁻¹' S n,.iUnion fun n => treeMarks_measurable (hS n),
      fun Ω _ x T F L hb => ?_⟩
    filter_upwards [ae_all_iff.2 fun n => he n Ω x.primary (marked_of_surface κ x hb.1)] with z hz
    rw [mem_iUnion]
    refine exists_congr fun n => ⟨fun h => ?_,fun h => ?_⟩
    · obtain ⟨j,hj,hj'⟩ := ((show ∀ᶠ j in atTop, z ∈ finiteChartEvent x.primary c n j from h).and
        (hz n)).exists
      exact hj'.1 hj
    · exact (hz n).mono fun j hj => hj.2 h
  · obtain ⟨A,hA,hAl⟩ := g1 κ c hc
    obtain ⟨B,hB,hBl⟩ := g2 κ c hc
    have hm := (hA.comp treeMarks_measurable).prodMk (hB.comp treeMarks_measurable)
    refine ⟨fun v => (A (treeMarks v),B (treeMarks v)),hm,fun Ω _ x T F L hb => ?_⟩
    have hp := marked_of_surface κ x hb.1
    refine Cut.cut_eq h1 h2 hb c _ hm ?_
    filter_upwards [hAl Ω x.primary hp,hBl Ω x.primary hp] with z hz hz'
    exact hz.prodMk_nhds hz'
  · have hr (r : ℕ) : SharedPlaces κ c fun x P m => refinedCell c b x P m (refineCode r) := by
      rcases refineCode r with ⟨i,a⟩ | ⟨k,s,t⟩
      · exact g4 κ c hc b i a
      · exact g5 κ c hc b k s t
    choose W hW he using hr
    refine ⟨fun v r => P591.gaugeRead g (inputSphere v,W r v),measurable_pi_iff.2 fun r =>
      (P591.gaugeRead_measurable g).comp (inputSphere_measurable.prodMk (hW r)),
      fun Ω _ x T F L hb => ?_⟩
    filter_upwards [ae_all_iff.2 fun r => he r Ω x hb.1] with z hz
    funext r
    change placesOf (spatialUpperLimit fun j => gaugePlacement g x z.1 j ''
      refinedCell c b (x.primary.finite j z.1) (x.primary.scale j) z.2 (refineCode r)) = _
    rw [P591.gaugePlacement_image,P591.gaugeRead_eq,hz r]
    rfl
  · obtain ⟨W,hW,he⟩ := g6 κ c hc b
    choose W' hW' he' using g8 κ c hc
    refine ⟨_,P591.protects_measurable ((P591.gaugeRead_measurable g).comp (inputSphere_measurable.prodMk hW))
      (fun i => (P591.gaugeRead_measurable g).comp (inputSphere_measurable.prodMk (hW' i))) (IGBlueprint.pt '' K)
      (c.groups.getD b.val []),fun Ω _ x T F L hb => ?_⟩
    filter_upwards [he Ω x hb.1,ae_all_iff.2 fun i => he' i Ω x hb.1] with z hz hz'
    rw [P591.protects_iff g x c b K hK z,hz]
    simp only [hz']
    rfl

/-- The step of P591 follows from the same gaps. -/
theorem ChartsFromInput_plan (g1 : Gap1) (g2 : Gap2) (g3 : Gap3) (g4 : Gap4) (g5 : Gap5) (g6 : Gap6) (g8 : Gap8)
    (h1 : ChartCutBorel) (h2 : BlockReadoutBorel) : ChartsFromInput :=
  chartsFromInput_of_shared (SharedCharts_plan g1 g2 g3 g4 g5 g6 g8 h1 h2)

theorem SurfaceFamilyExists_plan (h1 : CriticalFK.P1599.WholeSupply) (h4 : CriticalFK.P1599.AllSizes)
    (hR : CriticalFK.P557.FamilyRecoupling) : CriticalFK.I01.SurfaceFamilyExists :=
  P1599.surfaceFamilyExists_of h1 h4 hR

theorem T7_24_family_actual_plan (h1 : CriticalFK.I01.P7_23_actual)
    (h2 : CriticalFK.I01.L7_20_kernels_actual) (h3 : CriticalFK.I01.L7_20_readout_actual)
    (h4 : CriticalFK.I01.SurfaceBlockExtractionExists) (h5 : CriticalFK.I01.FieldInputMeasurable)
    (h6 : CriticalFK.I01.ChartCutBorel) (h7 : CriticalFK.I01.BlockReadoutBorel)
    (g1 : CriticalFK.P599.Gap1) (g2 : CriticalFK.P599.Gap2) (g3 : CriticalFK.P599.Gap3)
    (g4 : CriticalFK.P599.Gap4) (g5 : CriticalFK.P599.Gap5) (g6 : CriticalFK.P599.Gap6)
    (g8 : CriticalFK.P599.Gap8) :
    CriticalFK.I01.T7_24_family_actual :=
  T7_24_family_of h1 h2 h3 h4 h5 (SharedCharts_plan g1 g2 g3 g4 g5 g6 g8 h6 h7)

end CriticalFK.P599
#print axioms CriticalFK.P599.SurfaceFamilyExists_plan
#print axioms CriticalFK.P599.T7_24_family_actual_plan
