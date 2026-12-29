import CriticalFK.P542Volume

/-! P542: the two pieces of its plan which belong to nobody else (Corollary 8.4 for the maps with exactly n edges,
p. 148). The other pieces are those of P557 (one coupling for each size, recoupling, the advance). -/
noncomputable section
open Set MeasureTheory Filter Topology
namespace CriticalFK.P542
open CriticalFK.I01

/-- The chart events of the mosaics settle for the maps with exactly n edges: for each request, almost every sample and
almost every marks, "all pieces are valid" and "the mosaic is admissible" are eventually constant, so that an extraction
restricts to subsequences (`P542.surface_restrict`, proved). The events are decided by finitely many comparisons of
genealogical keys, first eligible targets, ranks and named endpoints; these converge (`PrimaryLabels`,
`PrimaryObservationCauchy`, `HasMosaicLimits`), and the limits have no ties because the marks have continuous laws
(S08.P5_11; the comparisons are listed in P551Stability, P551.code_eq_of_parts). Close to `P551.Gap3` and `P551.Gap4`, whose lemmas should be used. -/
def Gap3 : Prop :=
  ∀ (n : ℕ → ℕ) (Ω : Type) [MeasurableSpace Ω] (x : RawSurfaceData Ω), IsUnitChartExtraction n x → Settled x.primary

/-- From one extraction of random size to all extractions of exact size at the same scales, in the chart `sphere`.
Take x with a Möbius map g from the chart `marks` independent of tree and marked surface. By Fubini the bound holds, for
almost all g, in the chart `marks`, and L7.27 (in the form `P701.L7_27_repaired`, only that chart) carries it to every y.
A countable dense set of g serves all g at once, since the tests are open with strict buffers. A ring which meets the
mark at infinity contains, after a cover by a fixed number of smaller balls, rings which avoid it (as in
`P542.advance_of_rings`, `P542.exists_test`, `P542.extremalLength_biUnion`), hence c' instead of c. If L7.27 stays or
becomes true in all charts, `P542.unitTransfer_of` (proved) gives this gap at once. -/
def Gap4 : Prop := UnitTransfer

end CriticalFK.P542
