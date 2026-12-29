import CriticalFK.P1404Joint
import CriticalFK.P1299Plan
import CriticalFK.P1302Sizes

/-! P1404: `P1299.Gap3` from the stability of the chart and from the vanishing mass of the charts with a dead sweep. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal
namespace CriticalFK.P1404
open I01 P562 P564

/-- The chart does not read the seeds of its retained disks. -/
def StableAll : Prop := ∀ c : FiniteChartCode, c.Separable → Stable c

/-- Charts in which a sweep cuts off no disk of positive perimeter have vanishing mass. -/
def DeadRare : Prop :=
  OnBlockCharts fun p _ _ c => ∀ bound, Tendsto (fun j => finiteChartMeasure p c bound j
    {z | ¬ P1302.LiveSweeps (finiteMosaicPieces (p.finite j z.1) (p.scale j) c.key.requests z.2)}) atTop (𝓝 0)

section
variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {c : FiniteChartCode} {bound j : ℕ}

/-- The good charts of number j. -/
def goodSet (p : PrimaryData Ω) (c : FiniteChartCode) (j : ℕ) : Set (Ω × MosaicMarks) :=
  {z | Good c (p.scale j) (p.finite j z.1) z.2}

theorem goodSet_measurable (hf : Measurable (p.finite j)) : MeasurableSet (goodSet p c j) :=
  measurableSet_setOfPred.2 ((good_measurable c (p.scale j)).comp ((hf.comp measurable_fst).prodMk measurable_snd))

theorem chart_finite [IsProbabilityMeasure p.law] : IsFiniteMeasure (finiteChartMeasure p c bound j) := by
  have : IsProbabilityMeasure seedLaw := P1302.seedLaw_prob
  have : IsProbabilityMeasure seedsLaw := P1302.seedsLaw_prob
  have : SFinite mosaicMarkLaw := by unfold mosaicMarkLaw; infer_instance
  refine ⟨?_⟩
  rw [finiteChartMeasure, Measure.restrict_apply_univ]
  refine lt_of_le_of_lt (measure_mono (t := univ ×ˢ {m | boundedChartMarks c bound m}) fun z hz => ⟨trivial, hz.1⟩) ?_
  rw [Measure.prod_prod, measure_univ, one_mul]
  exact P1302.boundedMarks_finite c bound

end

end CriticalFK.P1404
