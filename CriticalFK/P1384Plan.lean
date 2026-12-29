import CriticalFK.P1384Main
import CriticalFK.P548Plan
import CriticalFK.P703Plan
import CriticalFK.P535Final

/-! P1384, plan for `P703.Gap3`: the budgets of the maps with exactly n edges. Everything is proved except a recoupling
with ALL readings (`Gap1`). -/
noncomputable section
open Set MeasureTheory Filter Topology
namespace CriticalFK.P1384
open CriticalFK.I01

/-- Recoupling for the maps with exactly n edges with ALL readings of L7.26 (`HasSurfaceLimits`: three charts, passages in
units b, extremal lengths), keeping only the law of the chart of each stage (`P1384.SameCharts`). `P1382.UnitRecoupling`
(P1382) gives the same coupling and the charts, but only the limits of the extremal lengths in the chart of the
sphere; add the other readings to its countable vector. Readings of the finite map alone (chart `.finite`) and in the chart
of the sphere: Borel functions of the stage (`P538ELMeasurable`, `P589Profiles`). HARD POINT, chart `.marks`: these
readings use the marks of the ONE limit sphere, while a stage converges only with its own copy of the sphere. Make the marks of the copies converge, and compare the reading with buffer k with the readings of the
copy at nearby buffers (`P1384.rf_mono`, `test_le_rf`); convergence at a fixed buffer also needs that the limit does not
jump there, so perturb the marks by a small random dilation and translation (the law of the sphere stays in its class).
If the hard point fails, weaken L7.26 to the profiles of `.marks` without limits. -/
def Gap1 : Prop :=
  ∀ (n : ℕ → ℕ) (Ω : Type) [MeasurableSpace Ω] (x : RawSurfaceData Ω), IsUnitChartExtraction n x →
    ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (y : RawSurfaceData Ω') (r : ℕ → ℕ),
      StrictMono r ∧ IsUnitChartExtraction (n ∘ r) y ∧ SameCharts x y r ∧ HasSurfaceLimits y (sizeUnits b (n ∘ r))

/-- "All pieces of a request are valid" is eventually constant. This is `P548.Gap1`, which P1513 proves: NOT a new
task; put `CriticalFK.P1513.Gap1_of` here. -/
def Gap2 : Prop := P548.Gap1

/-- "The mosaic is admissible" is eventually constant. -/
def Gap3 : Prop := P548.Gap2

/-- The budgets of the maps with exactly n edges. -/
theorem Gap3_plan (g1 : CriticalFK.P1384.Gap1) (g2 : CriticalFK.P1384.Gap2) (g3 : CriticalFK.P1384.Gap3)
    (hE : CriticalFK.I01.CommonExtractionExists) (h85 : CriticalFK.I01.P8_5) (h26 : CriticalFK.I01.L7_26_actual)
    (hS : CriticalFK.S02.CLE4SphereLaw) (h9 : CriticalFK.S08.P5_9) (h6 : CriticalFK.S10.P6_1)
    (hX : CriticalFK.I01.WholeWallExhaustion) : CriticalFK.P703.Gap3 := by
  intro n Ω _ x hx hl
  obtain ⟨Ω', m, y, r, hr, hy, hxy, hyl⟩ := g1 n Ω x hx
  exact budgets hE h85 (P589.SpatialProfilesMeasurable_of P535.VariationalMeasurability_repaired_of) hS h6.1
    (P705.BothColours_of hS h9 h6 hX) h26 hx hl hr hy
    (P548.settled_of g2 g3 (Or.inr ⟨_, hy.1⟩) hy.2.1) hxy hyl

end CriticalFK.P1384
#print axioms CriticalFK.P1384.Gap3_plan
