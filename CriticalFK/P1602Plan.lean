import CriticalFK.P557Plan
import CriticalFK.P1602Main
import CriticalFK.P1602Choice
import CriticalFK.P1602Ring
import CriticalFK.P599Plan
import CriticalFK.P701Plan

/-! PLAN for `P557.Gap4`. New work: Gap1 to Gap3, three disjoint parts of
`P1602.PooledShells`; none of them uses another one. `P557.FrameKernels` is not needed here: everything is read in the chart `marks`. It is
`P557.Gap7`, needed for the way back to the chart `sphere` in the advance. -/
noncomputable section
namespace CriticalFK.P1602

/-- Pools for the central loop alone (pp. 128--130, 139). Given both fields (random size) the central loop is loop l with
chance g(s_l)/Z, s_l its length in the unit P, g a power times exp(-s-1/s); so inside a ring the chances are local up to
one factor. Give every loop in the ring an exponential clock E_l. For label i the candidate is the loop with the least
E_l/g(2^-i s_l); for large i this is the longest loop, because g is tiny at small lengths: the list of candidates for all i
is finite. At the prototype draw the central loop from the clocks, but with a small chance (proportional to 1/Z, times a local
factor) from the list, with tiny local weights; the clocks get the remaining, still local, weights. So the pool stays independent of
the fields and every candidate has positive chance: this gives `moved`. Clocks of disjoint rings are independent. TEST: one
candidate instead of a list makes `moved` false, since g is not a power. Files: P1602Ring, S48DefsFan
(`mixedLength`), S09StatementsSpatial (P5_18: law of loop and sphere), P704Reduce, P705Target, P1602Fields. -/
def Gap1 : Prop := RootPools

/-- Pools for directions, sources and targets near the ring, on top of any pools for the central loop. A pool holds, in an order read
from the fields in the ring: the directions of the loops in it (fair coins), and for every side of an arc or loop in it, and every
layer, points of the boundary length with independent times; the source and the targets in the ring of a caller are read
from the points on its rim in the order of the times. Draw the pool from the exploration by the reverse conditional law; the rest is
fresh. The part for the central loop is given: it reads fields and loop only, so the new part is independent of it. `knows`:
finitely many candidates for the central loop, then `S10.P6_1_local`, `S11.P6_11`, `S11.C6_15` as in `P598.Gap5`. `moved`: the
recipe reads only what `SliceAlike` keeps. Encode both parts in one `Seeds`. Start after `P598.Gap5` (P1550), whose lemmas do
one ring; new are several rings at once and `moved`. Files: P598Slice, P598Glue, P227, P1602Ring. -/
def Gap2 : Prop := SamplePools

/-- One coupling of two inputs with their explorations; no pools. The construction is that of `P701.Gap4` (`SharedBalls`)
over the fields of `P701.Gap8` (balls of radius ρ n about finitely many points, summed over n with weights): same loops,
same colours, same directions, same central loop after the similarity (its chance is positive on both sides); sources and targets in the
ring are the same points, those elsewhere are drawn again, since lengths changed in the balls. New against
`P701.Gap4`: the statement keeps the two explorations, the whole central loop and its colours. The similarity fixes ∞, so the third
mark stays on its side: `onRed` is kept. The base level (two values) is not compared, since a given q may tie it to anything. Start
after `P701.Gap4` (P1623); take its lemmas, not its text. Files: P1602Ring, P701Gaps, P701Zoom, P598Slice; steps
S43.WholePlaneMobius, S14.BoundaryRemeasure. -/
def Gap3 : Prop := SharedSlices

/-- **`P557.Gap4`** from the three pieces, the pieces of P598, P599 and P701, and named steps. -/
theorem Gap4_plan (hF : CriticalFK.I01.FieldInputMeasurable) (h2 : CriticalFK.I01.L7_20_kernels_actual)
    (h3 : CriticalFK.P701.Gap9) (h4 : CriticalFK.I01.SurfaceBlockExtractionExists)
    (h5 : CriticalFK.I01.ChartsFromInput) (h6 : CriticalFK.I01.ChartCutBorel) (h7 : CriticalFK.I01.BlockReadoutBorel)
    (a1 : CriticalFK.P598.Gap1) (a2 : CriticalFK.P598.Gap2) (a3 : CriticalFK.P598.Gap3) (a4 : CriticalFK.P598.Gap4)
    (a6 : CriticalFK.P598.Gap6) (a7 : CriticalFK.P598.Gap7) (a8 : CriticalFK.P598.Gap8)
    (b1 : CriticalFK.P599.Gap1) (b2 : CriticalFK.P599.Gap2) (b3 : CriticalFK.P599.Gap3) (b4 : CriticalFK.P599.Gap4)
    (b5 : CriticalFK.P599.Gap5) (b6 : CriticalFK.P599.Gap6) (b8 : CriticalFK.P599.Gap8)
    (c1 : CriticalFK.P701.Gap1) (c5 : CriticalFK.P701.Gap5) (c6 : CriticalFK.P701.Gap6)
    (g1 : CriticalFK.P1602.Gap1) (g2 : CriticalFK.P1602.Gap2) (g3 : CriticalFK.P1602.Gap3) : CriticalFK.P557.Gap4 :=
  catalogue_of hF h2 h3 h4 (realization_of a4) (pooledShells_of hF g1 g2 g3) (choiceFromKnows_of h5 hF a1 a2 a3 a6 a7 a8)
    (P599.SharedCharts_plan b1 b2 b3 b4 b5 b6 b8 h6 h7) c1 c5 c6

end CriticalFK.P1602
#print axioms CriticalFK.P1602.Gap4_plan
