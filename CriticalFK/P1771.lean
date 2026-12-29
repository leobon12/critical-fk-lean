import CriticalFK.P1771Term
import CriticalFK.P1771Level
import CriticalFK.P1772
import CriticalFK.P1860Point

/-! P1771: `P1624.Gap3`. At almost every stable chart the finite maps form a run whose limit cut is the cut of the surface (`P1772.late_run`,
`P1772.cut_limit`); so `entry_ok` applies to the trees of all entries. The constant of the clock is 1, the function of the names is `split`. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1771
open I01 S08 P1153 P1159

/-- What is known of almost every limit tree. -/
theorem known_ae (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) {Ω : Type} [MeasurableSpace Ω] {κ : SurfaceKind}
    {p : PrimaryData Ω} (hp : P599.IsMarked κ p) : ∀ᵐ ω ∂p.law, Known (p.limit ω).tree ∧ ∀ a, Level (seen ((p.limit ω).tree a)) := by
  have X := (P1468.kind_ae h1 h3 hp).1
  filter_upwards [P1772.nodes_route h1 h3 hp, P1694.properSet_ae h1 h3 (P1469.kind_of hp), P964.base_ae X, X.conv, P964.keyed_ae h1 h3 X,
    level_ae h1 h3 hp] with ω a1 a2 a3 a4 a5 a6
  exact ⟨⟨P1694.properSet_proper a2, a1, fun a n => P1860.first_spot ⟨a3, a4, a5⟩ a⟩, a6⟩

/-- **`P1624.Gap3`: every node of an entry is a route, and its names split its perimeter.** -/
theorem Gap3_of (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) : CriticalFK.P1624.Gap3 := by
  refine ⟨1, split, fun κ Ω _ x T F L hb c hc _ => ?_⟩
  have hp := P599.marked_of_surface κ x hb.1
  have X := (P1468.kind_ae h1 h3 hp).1
  have := X.prob
  have := P599.Cut.markLaw_sfinite
  obtain ⟨B, -, hg, hB⟩ := P1469.good_set h1 h3 hp
  refine (ae_allCharts x.primary c _).2 fun bound => ?_
  have hS : MeasurableSet (stableChartEvent x.primary c bound) := measurableSet_setOfPred.2
    (P1819.ev_measurable fun j => measurableSet_setOfPred.1 (P1115.event_measurable x.primary c bound j (X.finite j)))
  have hR : ∀ᵐ z ∂limitChartMeasure x.primary c bound, Known (x.primary.limit z.1).tree ∧ ∀ a, Level (seen ((x.primary.limit z.1).tree a)) :=
    ae_restrict_of_ae (Measure.quasiMeasurePreserving_fst.ae (known_ae h1 h3 hp))
  filter_upwards [P1469.whole_ae h1 h3 hp hc hg hB bound, (ae_allCharts x.primary c _).1 (P1772.cut_limit h1 h3 hb hc) bound, hR, ae_restrict_mem hS]
    with z a1 a2 a3 hz b i a v hv
  obtain ⟨w, hw⟩ := a1 hz
  obtain ⟨N, -, r⟩ := P1772.late_run (hw.strong hg X.scale) a2
  exact (entry_ok r a3.1 a3.2 (some b) i).normal hv

end CriticalFK.P1771
#check (CriticalFK.P1771.Gap3_of : CriticalFK.S48.TreeExists → CriticalFK.S48.FanTheorem → CriticalFK.P1624.Gap3)
#print axioms CriticalFK.P1771.Gap3_of
