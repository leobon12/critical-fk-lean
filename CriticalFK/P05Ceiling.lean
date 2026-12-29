import CriticalFK.P05DiskCeiling
import CriticalFK.P05CeilingBasic
import CriticalFK.S01StatementsLocal

noncomputable section
open MeasureTheory Set Filter Topology Metric
open IGBlueprint
namespace CriticalFK.P05

/-- Page 12, the full circle-average ceiling on every fixed compact subset.
The stronger bounded-window comparison proves the assertion without using
P40's quantitative circle bounds. -/
theorem U2_1_Ceiling_proved : CriticalFK.S01.U2_1_Ceiling := by
  intro z r hr K hK hKD
  let U := CriticalFK.S01.diskWindow z r
  have hU : Bornology.IsBounded (points U) := isBounded_ball
  obtain ⟨R, hR, hKR⟩ := compact_circle_collar U hK hKD
  have hb := bounded_window_ceiling U hU hK hR hKR
  refine ⟨R, hR, hKR, hb, ?_⟩
  letI : IsProbabilityMeasure (CriticalFK.S01.diskLaw z r) :=
    IGBlueprint.Lib.N25_2.isProbabilityMeasure_gffLaw
      (LQGMetric.zbAdmissible_of_isBounded hU) locallyIntegrableOn_zero
  let X : K × Ioo (0 : ℝ) R → Fld U → ℝ := fun p g =>
    quantumCircle g p.1 p.2 - 2 * Real.log (1 / (p.2 : ℝ))
  have hb' : ∀ᵐ g ∂CriticalFK.S01.diskLaw z r, ∃ C : ℝ, ∀ p, X p g ≤ C := by
    filter_upwards [hb] with g hg
    obtain ⟨C, hC⟩ := hg
    exact ⟨C, fun p => hC _ p.1.2 _ p.2.2⟩
  simpa only [X, Prod.forall, Subtype.forall] using tendsto_ceiling_probability X hb'

theorem U2_1_Ceiling_of (h : CriticalFK.S01.U2_1_CircleBounds) :
    CriticalFK.S01.U2_1_Ceiling := U2_1_Ceiling_proved

end CriticalFK.P05
