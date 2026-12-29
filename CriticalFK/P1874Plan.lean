import CriticalFK.P1874Assembly
import CriticalFK.H20Plan

/-! P1874, plan of `H20.Gap5`. A direct redraw of the marks puts the old marks at EXACT places inside the wall, and the fields at the small
place have no such points. So the place is spread first (Gap1), then the marks are drawn again (Gap2, Gap4), then one goes to the small
place (Gap5). Words: `P1874Defs`; proved: `P1874Walls`, `P1874Assembly`. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1874
open I01 P567

/-- From the prototype to ONE place y = (z,a) off the marks; no wall, constant uniform in offset and event. This is P1747 read backwards: the patch of T7.24 lies at
the place (K the image of closedBall 10 (9/2), U the image of ball 10 5; `IsPatches` holds), and the prototype is the shell, seen by the inverse map w ↦ (w - z)/a. Take a
contrary sequence of (offset, event) on one input (`OrdinarySurfaceCompanion`), `P1747.pool_bound` with the truncation of `P1747.family_bound`, then `U8_2_conversion_actual`
with t = 1 and the inverse map, as in `P1747.shell_bound` (`P1747Family`, `P1747Shell`, `P1747`: the constant names of the band must be made general). Needed besides: moving
the tests there and back gives the profile itself, since it is a supremum over larger tests (`P705.profiles_mono`, `P705.region_between`, P705Moved, P546Reads); and
fields near the prototype against fields near the place (`P1451.ordinary_class`, `P1604.window_ac`). Named steps: those of `P1747.Gap5_of`. -/
def Gap1 : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] [StandardBorelSpace Ω] (x : OrdinaryExtractions Ω) (ξ : ℝ), ToPlaces x.val ξ

/-- The marks 0 and 1 are drawn again, the mark at ∞ stays. m F is the square of the normalized area of the field F.1 (a Borel function of the field: `P569Area.area_read`,
P250); it charges the outside of every disk. Null sets: for `P1604.real.prod auxiliaryLaw` the pair (new fields, old marks) has the same law as (fields, new marks) (`S01.P2_6`,
P49, `P1433.marks_swap`, P1627; height: charge two; `P705.affine_field` for J), then `P1451.ordinary_class`. Kernel: companion surface y, the surface with fresh marks
`P1704.fresh` (`P1833.fresh_surface`, `fresh_input`, and `fresh_profiles`: the profiles in the chart `sphere` are EQUAL); keep the third mark; the profiles in the chart `marks` are those of the chart `sphere`
moved by `gaugeMap .marks`, so old and new chart differ by the affine map; `P8_7_actual` for both surfaces and `P705.transfer_offset`. If only one extraction is used, `P1764.reading` gives the same. -/
def Gap2 : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] [StandardBorelSpace Ω] (x : OrdinaryExtractions Ω) (ξ : ℝ), Redraw x.val ξ

/-- The read, and both fields in the chart of the place, are measurable in place and sample together, off a null set. Fields: h ↦ h(z + a ·) tested with φ is h tested with the moved φ, continuous in (z,a) for each
distribution h (a ≠ 0), measurable in h; countably many φ generate the sets (search `exists_recorded_pullback`, `P348.measurable_pull`, `P1627Scale`). Second field: the same for the
reduced field. Profiles: a countable supremum, and `TestInto z a c c'` is an open condition on (z,a) with a ≠ 0, because the slack 1/(k+1) may be replaced by the closed
region with slack 1/(k+2), which is compact on the sphere; `P519.OrdinaryProfilesMeasurable_of`. No named step is needed. -/
def Gap3 : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] [StandardBorelSpace Ω] (x : OrdinaryExtractions Ω) (ξ : ℝ), JointRead x.val ξ

/-- Places spread by Lebesgue measure, marks drawn again: places off the marks. Measure theory only. For almost all (F,y) new marks outside the image of closedBall 10 8 under
`wideChart t y` have positive probability, so they have probability ≥ δ off a small set of (F,y) which does not depend on E. In the chart of the new marks m the place y becomes
g⁻¹ y, g = (m.1, m.2 - m.1); it lies in `freePlaces t`; zoomed fields compose (`P701.zoom_id`, `P1602.pull_comp`), so the read of the fields and `Good` are the SAME; the profiles
have the kernel of the new fields (last clause of `Redraw`; the moved tests of y use tests in one compact set only, `P705.MovedCompact_holds`; moves compose as in Gap1). Given new fields and old marks, g⁻¹ y
has a density. So the law of (new fields, new place) is absolutely continuous, and `P557.small_mean` gives c', uniformly in i and E. `JointRead` is proved in Gap3; its
second clause (`wideChart t` keeps the null sets of places) with `P705.WallsLocal_of` makes `Good` null measurable in place and sample. -/
def Gap4 : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] [StandardBorelSpace Ω] (x : OrdinaryExtractions Ω) (ξ : ℝ), Redraw x.val ξ → JointRead x.val ξ → Spread x.val ξ

/-- From spread places off the marks to the small place, t fixed. For ONE place y use `OrdinaryKernelConversion` with m = i, (z,a) = `wideChart t y`, c = 10, R = 8, K = closedBall 10 (5t): inside a
wall both kernels are one function of the fields on `wide`; the read at y is the small read of the moved profiles (moves compose, as in Gap1), and `P1747.prob_section` writes both probabilities as
integrals. The local fields at y have no null sets which are new for the prototype (`P1451.ordinary_class`, `P1604.window_ac`; `FreeDisk`), so the probability at y is small when the
small place has small probability, uniformly in i and E. Then a contrary sequence and dominated convergence in y (`JointRead` for measurability in y, `P705.WallsLocal_of` for the event `Good`).
Named steps: `I01.OrdinaryKernelConversion` and those of `P1451.ordinary_class`. -/
def Gap5 : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] [StandardBorelSpace Ω] (x : OrdinaryExtractions Ω) (ξ : ℝ), JointRead x.val ξ → ToSmall x.val ξ

theorem Gap5_plan (g1 : CriticalFK.P1874.Gap1) (g2 : CriticalFK.P1874.Gap2) (g3 : CriticalFK.P1874.Gap3) (g4 : CriticalFK.P1874.Gap4)
    (g5 : CriticalFK.P1874.Gap5) (hC : CriticalFK.S02.CLE4SphereLaw) (h9 : CriticalFK.S08.P5_9) (h6 : CriticalFK.S10.P6_1)
    (hw : CriticalFK.S43.WholePlane) (hm : CriticalFK.S43.WholePlaneMobius) : CriticalFK.H20.Gap5 := by
  intro Ω _ _ x ξ
  have hx := x.property.1
  have : IsProbabilityMeasure x.val.law := hx.2.1
  have hj := g3 Ω x ξ
  exact small_walls_of (P513.fieldLaw_finite x.val hx.2.2.2.1) (g1 Ω x ξ) hj (walls_at_scale hC h9 h6 hw hm hx)
    (g4 Ω x ξ (g2 Ω x ξ) hj) (g5 Ω x ξ hj)

end CriticalFK.P1874
#print axioms CriticalFK.P1874.Gap5_plan
