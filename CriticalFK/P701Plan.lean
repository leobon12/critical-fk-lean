import CriticalFK.P701Weyl
import CriticalFK.P701Area
import CriticalFK.P701Conv

/-! PLAN for `I01.L7_26_actual`, `I01.L7_27_actual`, `I01.U8_2_conversion_actual`, in their REPAIRED texts
`P701.L7_26_repaired`, `P701.L7_27_repaired`, `P701.U8_2_conversion_repaired` (`P701Defs.lean`): the present texts are
wrong in the chart `sphere` and L7.26 is too weak. Eight pieces are missing; their texts are in
`P701Gaps.lean`, with the notions of `P701Defs.lean`. Proved: everything between the pieces and the three statements. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P701
open I01

/-- One subsequence of scales on which both surfaces have block extractions for the SAME reading Φ, with unchanged joint
law of embedded input and profiles. Idea: apply `I01.SurfaceBlockExtractionExists` to x; restrict y to that subsequence
(a surface and its profile limits pass to subsequences) and apply it to y; restrict the blocks of x to the second
subsequence. The readers are `stageReaders Φ (T.restrict r)`, so check that they restrict with the units, and that
liminf profiles do not change (`HasSurfaceLimits`). Files: I01DefsActualUnits, I01DefsActualSurface,
I01StatementsActualSpatial, P701Transfer. Named step: SurfaceBlockExtractionExists. -/
def Gap1 : Prop := CommonBlocks

/-- One continuum description serves all surfaces, of random size and with exactly n edges, on all scales: the law of the
tree given the marked sphere (marks at 0, 1, ∞), and Borel functions which read stability, cut, places and protection of a
chart from marked sphere, tree and chart marks. Idea: the finite pairs have the same laws given the size, so the joint law
of tree and marked sphere has one regular conditional law (S08.P5_9, S09.P5_18, exact scaling); the reading functions are
almost sure limits of finite readings, and two surfaces with equivalent laws have the same limits. In the chart `marks`
the placement is fixed by the three marks. Files: P591Plan (its six pieces give each surface its own reader),
P591Identify, P591Cut, P591Reading. Named steps: ChartsFromInput, S08.P5_9, S09.P5_18. -/
def Gap2 : Prop := UniversalView

/-- A smooth change of the real field which is constant on U can be made with the same loops, sources and walls, and one
chart then serves both inputs (pp.136--137). Idea: loops are independent of the real field, so draw them once; given the
sphere, the tree law of `ViewData` has the sources as area typical points and the sides from boundary length, and both
laws change by a positive density (S14.BoundaryRemeasure, S14.WeightedJumpClock); choose equal sources with positive
probability, for almost every input (this gives the two coverage clauses). A separating chart around K in U exists by
P7_23_actual and L7_11, with cuts at typical times, and is kept by the change. Files: P320, P701Gaps, P701Defs
(`IsLift`, `SamePieces`, `SameNames`). -/
def Gap3 : Prop := SharedWeyl

/-- The same for a change of the real field in small balls about finitely many points off U, after w ↦ z + a w (p.139).
Idea: for each n couple the fields by P n and draw one set of loops, moved by the similarity (S43.WholePlaneMobius); off
the balls lengths and areas are those of the zoomed field, inside they change by a finite positive factor. For almost
every input a chart around K avoids the balls of radius ρ n for all large n, so the union over n reaches every input of x.
The three marks 0, 1, ∞ may be new: they lie in the balls or far away, and U avoids them. The construction of sources and
charts is that of Gap3 with `restrictField` off the balls instead of a Weyl change. Files: P701Gaps, P701Zoom,
I01StatementsActualConversion. Named steps: S43.WholePlaneMobius, S14.BoundaryRemeasure, P7_23_actual, L7_11. -/
def Gap4 : Prop := SharedBalls

/-- Boundary lengths, areas and clocks of a block are read from its places and the real field on U: if the places agree
under w ↦ z + a w and the field of y on U is that of x with its coordinate change minus log t, then the entries of y are
those of x in the unit t P. Idea: areas are the quantum areas of the limit cells (S08.P5_9), lengths the natural measure
on the loops, clocks the normalized number of small loops; each is local and scales by t to the power 1/2, 1 or the clock
power, as in `convertEntry`. The names of the labels are given (`SameNames`), so only perimeter, area and route remain.
Prove it for one code c and block b and use that codes are countable. Files: I01DefsActualUnits (`convertEntry`),
I01DefsActualSurface (`entryData`), P701Defs, P701Zoom. Named steps: S14.L7_26a, ChartsFromInput, E7_2_embedded_actual. -/
def Gap5 : Prop := EntriesFromPlaces

/-- L7.20 and L7.21 for tests moved by w ↦ z + a w: with a common chart and entries converted by t the profiles of y in K
and the profiles of x in z + a K have the same conditional law given the embedded input. Idea: copy the proof of
`L7_21_kernels_actual` with the reading Φ composed with the similarity; `movedProfiles` is a countable supremum of
profiles over larger tests (`P701.movedProfiles_measurable`), only tests with support in a compact part of the places
count, and refined pieces of y are preimages of those of x (`SamePieces`). For z = 0, a = 1 see
`P701.kernels_of_signature`. Files: I01DefsActualUnits, I01StatementsActualSpatial, P701Kernel, P705Defs. Named steps:
E7_2_embedded_actual, L7_20_kernels_actual, L7_20_readout_actual, L7_21_kernels_actual. -/
def Gap6 : Prop := MovedKernels

/-- A coupling of the field of the sphere of area one with a field from the class of spheres of random area: they differ by
a smooth function which vanishes on U (p.137). Idea: V is open and disjoint from U; add s f, f a bump supported in a ball
in V and s an independent Gaussian number, to the field of random area. By Cameron and Martin its law stays in the class,
the area is a continuous increasing function of s, and disintegrating over {area = 1} gives the law of the area one
sphere up to a density; correct the density by choosing the starting law. Files: P321 (`L7_27_refresh_of`), P315,
P701FieldsLaw; `freeRealLaw`, `unitRealLaw` in P701Defs. Named steps: S14.L7_27_refresh, S14.L7_27a, S14.L7_27b, S01.E2_1. -/
def Gap7 : Prop := RefreshPlane

/-- A coupling of the field of a sphere of random area, seen through w ↦ z + a w with height minus log t, with another
field of the same class which is equal to it off small balls about finitely many points S. Idea: S consists of 0, 1 and
their two preimages; both fields have the same logarithmic singularity at ∞, and off the balls the laws are equivalent;
inside the balls draw the second field from its conditional law given the outside. The auxiliary field J is invariant in
law under similarities (S10.P6_1 or P513). `FreeDisk` keeps S off the closed disk, so ρ n := δ / (n+1) with small δ.
Files: P343, P513 (`resampling`), P701Zoom, P701FieldsLaw. Named steps: S15.U8_2_localclass, S15.U8_2_conversion_boundary,
S10.P6_1. -/
def Gap8 : Prop := ZoomPlane

/-- `I01.L7_20_readout_actual` with one more property of the reading Φ: it serves also the tests which are moved by w ↦ z + a w, that is,
the map R of Lemma 7.20 reads moved places (`P1625.movedSignature`) as the profiles of the moved tests (`movedProfiles`). -/
def Gap9 : Prop := MovingReadout

theorem L7_26_repaired_plan (g1 : Gap1) (g2 : Gap2) (g3 : Gap3) (g5 : Gap5) (h20 : I01.L7_20_readout_actual)
    (h21 : I01.L7_21_kernels_actual) (hi : I01.FieldInputMeasurable) : L7_26_repaired :=
  L7_26_repaired_of g1 g2 g3 g5 h20 h21 hi

theorem L7_27_repaired_plan (g1 : Gap1) (g2 : Gap2) (g3 : Gap3) (g5 : Gap5) (g7 : Gap7) (h20 : I01.L7_20_readout_actual)
    (h21 : I01.L7_21_kernels_actual) (hi : I01.FieldInputMeasurable) (hC : S02.CLE4SphereLaw) (h9 : S08.P5_9)
    (h6 : S10.P6_1) (hX : I01.WholeWallExhaustion) :
    L7_27_repaired :=
  L7_27_repaired_of (L7_26_repaired_plan g1 g2 g3 g5 h20 h21 hi) g7 hC h6.1 (P705.BothColours_of hC h9 h6 hX) hi

theorem U8_2_conversion_repaired_plan (g1 : Gap1) (g2 : Gap2) (g4 : Gap4) (g5 : Gap5) (g6 : Gap6) (g8 : Gap8)
    (h20 : Gap9) (hi : I01.FieldInputMeasurable) (hC : S02.CLE4SphereLaw) (h9 : S08.P5_9)
    (h6 : S10.P6_1) (hX : I01.WholeWallExhaustion) :
    U8_2_conversion_repaired :=
  U8_2_conversion_repaired_of g1 g2 g4 g5 g6 g8 h20 hC h6.1 (P705.BothColours_of hC h9 h6 hX) hi

/-! The same plans for the installed texts. -/
theorem L7_26_actual_plan (g1 : Gap1) (g2 : Gap2) (g3 : Gap3) (g5 : Gap5) (h20 : CriticalFK.I01.L7_20_readout_actual)
    (h21 : CriticalFK.I01.L7_21_kernels_actual) (hi : CriticalFK.I01.FieldInputMeasurable) : CriticalFK.I01.L7_26_actual :=
  L7_26_repaired_plan g1 g2 g3 g5 h20 h21 hi

theorem L7_27_actual_plan (g1 : Gap1) (g2 : Gap2) (g3 : Gap3) (g5 : Gap5) (g7 : Gap7)
    (h20 : CriticalFK.I01.L7_20_readout_actual) (h21 : CriticalFK.I01.L7_21_kernels_actual)
    (hi : CriticalFK.I01.FieldInputMeasurable) (hC : CriticalFK.S02.CLE4SphereLaw) (h9 : CriticalFK.S08.P5_9)
    (h6 : CriticalFK.S10.P6_1) (hX : CriticalFK.I01.WholeWallExhaustion) : CriticalFK.I01.L7_27_actual :=
  L7_27_repaired_plan g1 g2 g3 g5 g7 h20 h21 hi hC h9 h6 hX

theorem U8_2_conversion_actual_plan (g1 : Gap1) (g2 : Gap2) (g4 : Gap4) (g5 : Gap5) (g6 : Gap6) (g8 : Gap8)
    (h20 : CriticalFK.P701.Gap9) (hi : CriticalFK.I01.FieldInputMeasurable)
    (hC : CriticalFK.S02.CLE4SphereLaw) (h9 : CriticalFK.S08.P5_9) (h6 : CriticalFK.S10.P6_1)
    (hX : CriticalFK.I01.WholeWallExhaustion) : CriticalFK.I01.U8_2_conversion_actual :=
  U8_2_conversion_repaired_plan g1 g2 g4 g5 g6 g8 h20 hi hC h9 h6 hX

end CriticalFK.P701
