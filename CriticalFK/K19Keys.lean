import CriticalFK.P1189
import CriticalFK.P2120Fair

/-! K19: valid keys are typical AND fair. The other keys have vanishing mass; used by P2122, P2123, P2126. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal
namespace CriticalFK.K19
open I01 P564

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {F : LocalReaders} {L : BlockLimits Ω} {c : FiniteChartCode}

/-- Typical and fair keys carry almost all mass in the limit. -/
theorem bad_keys (h : IsBlockExtraction p F L) (hc : c.Separable) (bound : ℕ) :
    Tendsto (fun j => finiteChartMeasure p c bound j {z | ¬ (KeyTypical c (p.scale j) (finiteKey p c j z) ∧ FairKey p c bound j (finiteKey p c j z))}) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (by simpa using (P1189.Gap1_of Ω p F L h c hc bound).add (P2120.Gap6_of Ω p F L h c hc bound))
    (fun _ => zero_le) fun j => (measure_mono fun z hz => ?_).trans (measure_union_le _ _)
  exact not_and_or.1 hz

end CriticalFK.K19
#print axioms CriticalFK.K19.bad_keys
