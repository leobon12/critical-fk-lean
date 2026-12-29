import CriticalFK.P705Companion
import CriticalFK.P705Sides
import CriticalFK.P705State
import CriticalFK.P705Moved
import CriticalFK.P705Walls
import CriticalFK.P705Local
import CriticalFK.P705Conversion

/-! PLAN for `I01.OrdinarySurfaceCompanion` (gaps 1, 2, 3, 5) and `I01.OrdinaryKernelConversion`. The texts of the gaps, with the notions in them, are in `P705Defs.lean` and `P545Defs.lean`.
Proved: everything between the gaps and the two statements, and the other pieces `EndsSplit`, `SeparatingLoop` (P705Sides), `BothColours` (P705Parity),
`StateFromArea` (P705State), `WallsLocal` (P705Walls), `MovedCompact` (P705Moved), `CompactLocality` from gap 4 (P705Local). -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P705

/-- One Borel reading of finite maps tends to area, loops, central loop and height of the limit with marks at 0, 1, ∞.
Idea: `read P` uniformizes the finite map with its marks at 0, 1, ∞ and returns the image of its area, of its loops, the image of
the marked loop, and half the log of its volume in units of P. Free maps: the uniformizations converge by hypothesis
(`TendstoUniformly`); push the clauses of `RawSurfaceData.SpatialComparison` (weak area, `FullLoopComparison`, marked loop,
volume) through them. Ordinary maps: `IsOrdinaryExtraction` has `S09.MarkedComparison` and `OrdinaryData.NormalizedComparison`;
the central loop is matched with a loop of the collection by its side areas, and this is where `AreasDistinct` is used.
First fix one `read` for both parts. Files: P705Values, P705Companion (`companion_single` shows the use),
P589Charts (`gaugeTarget_measurable`), P704Near (`squeeze_read`, `profiles_read`), P704Core (`gaugeLoop_measurable`),
P514Marks, P191. Named steps: S09.P5_18, S09.P5_16, I01.P8_5_surface. -/
def Gap1 : Prop := ReadingLimits

/-- Different loops of the critical sphere have different side areas. Idea: by `P701.normalized_eq` and `P513.normalized_law` it is
enough to fix a typical loop collection and draw the state from `ST2.Pcrit` independently; pairs of occurrences are countable.
For two different loops (disjoint traces, S08.P5_9) and two of their sides A, B with A ≠ B, one of A \ closure B, B \ closure A
contains a closed disk D without 0 and 1. Add t f to the field, f ≥ 0 a bump in D: the areas of A and B are compared before
normalization, one of them is strictly monotone in t and the other is constant, so equality holds for at most one t, and
Fubini in t with quasi-invariance gives probability zero. Quasi-invariance of the field: `P353.FullShiftStability_of` (f away from
the ends); area as chaos of the field: `P250.sphere_area_bridge`, `P46.compact_chart_local_limits`. Total mass is not kept by
the shift, so use the unnormalized field with an independent height. Named steps: S01.P2_9, S02.CLE4SphereLaw, S08.P5_9. -/
def Gap2 : Prop := DistinctAreas

/-- For the free maps the marks 0 and 2 lie on different sides of the marked loop in the finite map, for all large j, exactly
when they do in the limit. Idea: take the clauses of `RawSurfaceData.SpatialComparison`, all for the ONE placement H_j: images of
the marks tend to the marks, the image η_j of the marked loop tends to the central loop L in `ST3.dLoop`. The limit marks are
almost surely not on L (area has no mass on L). H_j is a homeomorphism, so `OppositeEnds` says that the two images lie in
different components of the complement of the range of η_j. A path in one component of the complement of L stays away from
η_j for large j; a small circle argument (or stability of the winding number modulo 2) gives the converse. Files: P705Sides
(`good_sample`, `ends_iff`), P514 (`opposite_of_marks`, `startSide`), P84 (`area_clause`). Named steps: S08.P5_9, S02.CLE4SphereLaw.
Test: the statement is for almost every ω and j may depend on ω. -/
def Gap3 : Prop := SidesLimit

/-- `P705.CompactLocality_of` (P705Local) derives from it what the conversion needs, for every compact K, so
the proof of P1432 closes this gap by `fun h => h`. For the idea and the files see the comment in `P545Plan.lean`. -/
def Gap4 : Prop := P545.SharedWall

/-- The colour of the first mark passes to the limit. B: the first mark of the finite map lies in the blue filling of the marked loop
(the loop is read from its blue side: bit `false` in `finiteMarked` and `marked`). Idea: `S09.MarkedComparison` sends the blue
filling to `S08.sideDomain L b` of the limit; the marks converge for the ONE placement H_j and the first limit mark is almost
surely not on L (`good_sample` in P705Sides). A point off L stays on its side of the image of the marked loop for large j: the same
argument on the plane as in Gap3 (stability of the side of a loop near L in `ST3.dLoop`), to be written once. B is Borel like
`P514.oppositeEnds_measurableSet`. Named steps: S08.P5_9, S02.CLE4SphereLaw. -/
def Gap5 : Prop := BlueLimit

theorem OrdinarySurfaceCompanion_plan (g1 : CriticalFK.P705.Gap1) (g2 : CriticalFK.P705.Gap2) (g3 : CriticalFK.P705.Gap3)
    (g5 : CriticalFK.P705.Gap5)
    (hf : CriticalFK.I01.SurfaceFamilyExists) (h8 : CriticalFK.I01.P8_5_surface) (hP : CriticalFK.S01.P2_9)
    (hC : CriticalFK.S02.CLE4SphereLaw) (h9 : CriticalFK.S08.P5_9) : CriticalFK.I01.OrdinarySurfaceCompanion :=
  OrdinarySurfaceCompanion_of_pieces g1 g2 (EndsSplit_of hC h9) g3 g5 (StateFromArea_of hP hC) hf h8

theorem OrdinaryKernelConversion_plan (g4 : CriticalFK.P705.Gap4) (hcomp : CriticalFK.I01.OrdinarySurfaceCompanion)
    (hconv : CriticalFK.I01.U8_2_conversion_actual) (h87 : CriticalFK.I01.P8_7_actual) (h6 : CriticalFK.S10.P6_1)
    (hU : CriticalFK.S10.U6_1b) (hh : CriticalFK.S10.U6_1h) (hC : CriticalFK.S02.CLE4SphereLaw) (h9 : CriticalFK.S08.P5_9)
    (hX : CriticalFK.I01.WholeWallExhaustion) : CriticalFK.I01.OrdinaryKernelConversion :=
  OrdinaryKernelConversion_of_pieces (BothColours_of hC h9 h6 hX) (WallsLocal_of h6)
    (CompactLocality_of g4 hC hU hh hcomp h87) MovedCompact_holds hcomp hconv h87 h6 hC

end CriticalFK.P705

#print axioms CriticalFK.P705.OrdinarySurfaceCompanion_plan
#print axioms CriticalFK.P705.OrdinaryKernelConversion_plan
#print axioms CriticalFK.P705.BothColours_of
#print axioms CriticalFK.P705.WallsLocal_of
#print axioms CriticalFK.P705.MovedCompact_holds
