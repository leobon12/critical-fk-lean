import CriticalFK.P1641Main
import CriticalFK.P1599Plan

/-! P1641: PLAN for `P1599.Gap5` (`P1599.StandardCopy`). Proved here (P1641Rec, Hits, Tree, Joint, Cells, Frame, Main): the
sample space is `Rec` = (finite maps with both charts, embedded input, countable reads); `rebuilt x` is the extraction which is
read from the record; subsequences; D7.1, encoding, mesh, joint clause, cells, labels, small cells, charts, neutrality,
laws. Open: seven clauses which hold at the record of almost every sample of x and have to pass to almost every point of
`Rec`. In each of them the clause at `record x ω` is the clause of x at ω (same maps, `place_stageOf`, `finiteCell_record`);
so only one thing is needed: the set of good e is universally measurable, or it holds and is contained in a universally
measurable set of good e (`ae_rebuilt`, `ae_rebuilt'`). -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1641
open I01 P557

/-- Moduli of sweeps and ends of the copy. Idea: caller, trace and states of a map are a countable measurable reading F of the
map (P505Measurable `finiteCaller_measurable`, `callerTrace_measurable`, P505Marks `finiteCaller_marks`, `callerTrace_marks`,
P505Discrete countable types, glue as in `P1157.two_callers`). The sets `exploredCell` and `z.disk.cell` are functions of F,
so `meets_measurable` (P1641Hits) makes the places of their images Borel for each j, l, r. Replace `Small ε` by `SmallB`
with ε = 1/(n+1) (`smallB_of`, `small_of`). The numbers s and t are real: the clause for fixed s is Borel in (e,s) jointly,
so "there is s" is a projection, `LQGMetric.UMeasurableSet.setOf_exists`. The lifetime is a Borel function of the node
(`forall_node`, `node_read`). End with `ae_rebuilt`. -/
def Gap1 : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (x : RawSurfaceData Ω), IsRawChartExtraction x →
    ∀ᵐ e ∂lawOf x, SweepMesh (rebuilt x).primary e ∧ EndMesh (rebuilt x).primary e

/-- Moduli and balances of the rings of the copy. Idea: as Gap1, with the central panel and the panels `facePanel` of the
steps as countable readings of the map: their slices are sets which depend on (class, trace, state, step) only
(I01DefsRingPanels; P1157 `two_callers` for the central ring, P505Marks for independence of the three marks). Images of
slices: `meets_measurable`, `smallB_of`, `small_of`. `RingBalance` and `SliceBalance` compare natural numbers read from
the same countable data; ε = 1/(n+1). "There is s": projection of a set Borel in (e,s), `LQGMetric.UMeasurableSet.setOf_exists`.
End with `ae_rebuilt`. -/
def Gap2 : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (x : RawSurfaceData Ω), IsRawChartExtraction x →
    ∀ᵐ e ∂lawOf x, RingMesh (rebuilt x).primary e ∧ RingBalance (rebuilt x).primary e ∧ SliceBalance (rebuilt x).primary e

/-- The requests of the copy. No spatial set occurs. For fixed (a,i), face, rational cutoffs and ranks the clause for the map
number j reads only: the caller of a, its trace, the caller of a++[i], `detachedCaller` (P505Measurable
`detachedCaller_measurable`), and the numbers `stepSize`, `palmBlue`; all are countable measurable readings of the map
(glue over classes and flags as in `P1157.two_callers`, marks by P505Marks). t and η are real: the clause is Borel in
(e,t,η) jointly; use `LQGMetric.UMeasurableSet.setOf_exists` over ℝ × ℝ. Node and lifetime: `exists_node`, `forall_node`
(P1641Tree). End with `ae_rebuilt`. -/
def Gap3 : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (x : RawSurfaceData Ω), IsRawChartExtraction x → PrimaryRequests (rebuilt x).primary

/-- The primitive observations of the copy are Cauchy. For fixed h, i the list of pieces is a countable reading of (map, neutral
marks), jointly measurable: `P1302.pieces_reader`, `P564.measurable_glue`, `P532.pieceValid_measurable` (validity). The image of
the cell of piece i meets a coded union of balls: a Borel test in (e,m), by `meets_measurable` with X = Rec × MosaicMarks. So
the two one-sided distances become `NearB` (`nearB_of`, `near_of`, `nearB_measurable`; the missing piece is the empty set)
and the whole clause is Borel in (e,m), with ε = 1/(n+1). `mosaicMarkLaw` is s-finite, so "for almost every m" is a Borel
condition on e: `measurable_measure_prodMk_left`. End with `ae_rebuilt'`. -/
def Gap4 : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (x : RawSurfaceData Ω), IsRawChartExtraction x →
    PrimaryObservationCauchy (rebuilt x).primary

/-- The clauses on placements, areas and marks of the copy. Mesh of the flags: one test for each flag number, `meets_measurable`
or `move_measurable` at a dense set of points; `ST3.rho` is a continuous distance on the sphere. Areas: the integral of a
continuous f against `placedArea` is measurable in e (Fubini and `move_measurable`; class fixed), a countable dense set of f
suffices, total masses are finite. Marks: `P266.uniformizationMeasurable`, `homeo_symm_measurable`. Last clause: numbers.
Positive placement: for a fixed class the set of g in C(S,S) such that g after a fixed uniformization is homotopic to some
conformal uniformization is open, because near maps are homotopic (`P262.homotopic_of_near`); the placement in this frame is
a Borel function of the stage (P1641Frame `pairOf_homeo_measurable`, P266). End with `ae_rebuilt`. -/
def Gap5 : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (x : RawSurfaceData Ω), IsRawChartExtraction x → ∀ᵐ e ∂lawOf x,
    (∀ j, S09.PositivePlacement ((rebuilt x).finiteMarked j e).1 ((rebuilt x).primary.placement e j)) ∧
    S09.placedFlagMesh (fun j => ((rebuilt x).finiteMarked j e).1) ((rebuilt x).primary.placement e) ∧
    S09.FiniteWeakly (fun j => S09.placedArea ((rebuilt x).finiteMarked j e).1 ((rebuilt x).primary.placement e j))
      (((rebuilt x).sphere e).1.1.1.2 : Measure ST1.Sphere) ∧
    (∀ i : Fin 3, Tendsto (fun j => (rebuilt x).primary.placement e j (((rebuilt x).primary.finite j e).2.1.1.2.val i)) atTop
      (𝓝 (((rebuilt x).sphere e).1.2 i))) ∧
    Tendsto (fun j => pairAreaUnit ((rebuilt x).primary.scale j) * (2 * (((rebuilt x).primary.finite j e).1 + 1) : ℝ)) atTop
      (𝓝 (Real.exp (2 * (rebuilt x).height e)))

/-- The matching of all loops in the copy. Fix for each class and each interface loop one simple parametrization of its
trace; a simple loop is determined up to distance 0 by its trace, so any choice of η may be replaced by "placement after
this one", which is measurable in e (`move_continuous`, `ST3.loopOf_continuous`). `intrinsicLength` is not known to be Borel:
replace it by a Borel version on the occurrences of almost every sphere (`P189.IntrinsicLengthCorrect_of` with
`P192.intrinsic_version_closed`; named step S08.P5_9), by the absolute continuity of the sphere's law. The matching for
given j and ε: finitely many source loops; "there are different occurrences b_i" is a projection from a finite power of the
Polish space of loops, with multiplicity counts (`ST3.loop_polish`, `ST3.collection_polish`, `ST3.finite_large_occurrences`,
P783Loops for measurable counting). ε rational. End with `ae_rebuilt`. -/
def Gap6 : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (x : RawSurfaceData Ω), IsRawChartExtraction x → ∀ᵐ e ∂lawOf x,
    S09.FullLoopComparison (fun j => ((rebuilt x).finiteMarked j e).1) ((rebuilt x).sphere e).1 ((rebuilt x).primary.placement e)

/-- The marked loop of the copy, with its two sides, filling areas and length. First at x: the areas of the two sides of the
placed marked loop converge, from weak convergence, dLoop → 0 and trace of area 0 (`P192.side_stable`, P192Count, P191Sides).
Filling areas and degree do not read the placement, so `S09.MarkedComparison` of x gives them. Then all is Borel in e: fix one
simple parametrization of the trace for every class and marked flag (any other has distance 0); `dLoop` is continuous;
`sideDomain` is measurable in the loop (P781Sets, P783Count); areas and degrees are countable readings of the map;
`intrinsicLength` by a Borel version at almost every sphere (`P189.IntrinsicLengthCorrect_of`, `P192.intrinsic_version_closed`,
named step S08.P5_9). End with `ae_rebuilt'`. -/
def Gap7 : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (x : RawSurfaceData Ω), IsRawChartExtraction x → ∀ᵐ e ∂lawOf x,
    (∃ η : ℕ → ST3.ParametrizedLoop,
      (∀ j, Function.Injective (η j) ∧ Set.range (η j) = (rebuilt x).primary.placement e j '' ST1.interfaceTrace
        (ST1.representative ((rebuilt x).primary.finite j e).2.1.1.1).1.val
        (ST1.representative ((rebuilt x).primary.finite j e).2.1.1.1).2 (markedLoop ((rebuilt x).primary.finite j e)).loop) ∧
      Tendsto (fun j => ST3.dLoop (ST3.loopOf (η j)) ((rebuilt x).sphere e).2.1) atTop (𝓝 0) ∧
      ∀ side : Bool, Tendsto (fun j => (S09.placedArea ((rebuilt x).finiteMarked j e).1 ((rebuilt x).primary.placement e j)
        (S08.sideDomain (ST3.loopOf (η j)) side)).toReal) atTop
        (𝓝 (((((rebuilt x).sphere e).1.1.1.2 : Measure ST3.Sphere) (S08.sideDomain ((rebuilt x).sphere e).2.1 side)).toReal))) ∧
    (∀ flip : Bool, Tendsto (fun j => S09.markedFillingArea ((rebuilt x).finiteMarked j e)
        (if flip then !((rebuilt x).finiteMarked j e).2.2 else ((rebuilt x).finiteMarked j e).2.2)) atTop
      (𝓝 ((((rebuilt x).sphere e).1.1.1.2 : Measure ST3.Sphere) (S08.sideDomain ((rebuilt x).sphere e).2.1
        (if flip then !((rebuilt x).sphere e).2.2 else ((rebuilt x).sphere e).2.2))).toReal)) ∧
    Tendsto (fun j => (S09.markedDegree ((rebuilt x).finiteMarked j e) : ℝ) / S03.B ((rebuilt x).finiteMarked j e).1.1) atTop
      (𝓝 (S09.intrinsicLength ((rebuilt x).sphere e).1.1.1 ((rebuilt x).sphere e).2.1))

/-- **`P1599.Gap5` from the seven clauses.** -/
theorem Gap5_plan (hm : CriticalFK.I01.MosaicLimitsExist) (ht : CriticalFK.S48.TreeExists) (hf : CriticalFK.S48.FanTheorem)
    (h1 : CriticalFK.P1641.Gap1) (h2 : CriticalFK.P1641.Gap2) (h3 : CriticalFK.P1641.Gap3) (h4 : CriticalFK.P1641.Gap4)
    (h5 : CriticalFK.P1641.Gap5) (h6 : CriticalFK.P1641.Gap6) (h7 : CriticalFK.P1641.Gap7) : CriticalFK.P1599.Gap5 := by
  refine standardCopy_of hm ht hf fun Ω _ x hx => ⟨?_,h3 Ω x hx,h4 Ω x hx,?_⟩
  · filter_upwards [h1 Ω x hx, h2 Ω x hx] with e a b using ⟨a.1,a.2,b⟩
  · filter_upwards [h5 Ω x hx, h6 Ω x hx, h7 Ω x hx] with e a b c
    obtain ⟨a1,a2,a3,a4,a5⟩ := a
    obtain ⟨⟨η,c1,c2,c3⟩,c4,c5⟩ := c
    exact ⟨a1,a2,a3,b,a4,⟨η,c1,c2⟩,⟨_,η,a1,a2,a3,b,c1,c2,c3,a4,c4,c5⟩,a5⟩

end CriticalFK.P1641
