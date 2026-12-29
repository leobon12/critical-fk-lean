import CriticalFK.S15DefsCharts
import CriticalFK.S15StatementsConclusions

noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.S15

variable {Ω X : Type} [MeasurableSpace Ω] [MetricSpace X]
  [MeasurableSpace X] [BorelSpace X]

/-- U8.5-raw, pp.147–148, chart-local version for the actual sphere carrier.
This is the preferred actual-data target: charge only paths within the specified
chart and retain every finite partition cap. The older U8.5-raw is the version
when X itself is a single planar chart. See the transcription repair ledger.
from: E8.1, P8.1, L7.21, L7.26, U8.5-charge, U8.5-advance. -/
def U8_5_raw_on (d : ChartReadouts Ω X) : Prop :=
  Tendsto d.perimeter atTop atTop →
    ∃ c C a : ℝ, 0 < c ∧ 0 < C ∧ 0 < a ∧
      ∀ᵐ ω ∂d.law, ∀ U : Set ℂ, d.ordinaryTest U →
        DensityBudgetOn (fun j => d.area j ω) (fun j => d.project j ω)
          (fun j => d.chartDomain j ω) (fun _ => 1) U c C a

/-- C8.4, pp.147–148, same printed conclusion with explicitly confined local
ring readouts. The global all-curve spherical-advance clause is unchanged.
from: C8.4a, C8.4b, U8.5-volume, using the chart-local raw budgets. -/
def C8_4_on (raw exact : ChartReadouts Ω X) : Prop :=
  C8_4 raw.toRawReadouts exact.toRawReadouts

end CriticalFK.S15
