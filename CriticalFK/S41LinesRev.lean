import IGBlueprint.Lib.N14_2Adjacent

/-! S41: reversibility of `SLE_4(a;b)` in the form of `turnCurve`. Only the library is imported (other files of this project put a
second topology on `Curve`). -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical

namespace CriticalFK.S41

/-- The curve read backwards in the chart `z ↦ -1/z`: the forces are exchanged. -/
theorem turn_adj {a b : ℝ} (ha : -2 < a) (hb : -2 < b) :
    (adjLaw 4 a b).map (fun c => (c.map exchange).rev) = adjLaw 4 b a := by
  have h4 : (0 : ℝ) < 4 := by norm_num
  have h := (Lib.N14_2.ordinary_adjacent (k := 4) ⟨h4, le_rfl⟩ a b ha hb).1
  have hc : ContinuousOn exchange (closure half) := Lib.N17_2Rev.continuous_exchange.continuousOn
  have hm : AEMeasurable (fun c : Curve => c.map exchange) (adjLaw 4 a b) :=
    Lib.N17_2Chart.aemeasurable_map isClosed_closure.isCompact hc (Lib.N3_2.ae_trace h4 (Lib.N3_2.ordered_adj a b))
  have hr : Measurable Curve.rev := Lib.N17_2Rev.continuous_rev.measurable
  have e : (adjLaw 4 a b).map (fun c => (c.map exchange).rev) = (inChart exchange (adjLaw 4 a b)).map Curve.rev :=
    (AEMeasurable.map_map_of_aemeasurable hr.aemeasurable hm).symm
  rw [e, Lib.N3_2.clause2_of h4 h hc, show exchange ∘ exchange = id from funext Lib.N3_2.exchange_exchange]
  unfold inChart
  rw [show (fun c : Curve => c.map id) = id from funext Lib.N1_1.map_id, Measure.map_id]

end CriticalFK.S41
