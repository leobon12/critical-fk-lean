import CriticalFK.P2124Regular
import CriticalFK.P615MapGood
import CriticalFK.P560Plan
import CriticalFK.P1578
import CriticalFK.P1579
import CriticalFK.P1691
import CriticalFK.P1692
import CriticalFK.P2123Limit

/-! P2168: almost every limit scale of a chart is regular: different sizes of jumps, infinitely many in each sweep. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal
namespace CriticalFK.P2168
open I01 P564 P1192 P2124

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {F : LocalReaders} {L : BlockLimits Ω} {c : FiniteChartCode}

/-- **Typical limit scales are regular.** -/
theorem regular_ae (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) (h : IsBlockExtraction p F L) (hc : c.Separable) (bound : ℕ) :
    ∀ᵐ s ∂(limitChartMeasure p c bound).map (fun z => (L.cut c z).1), Regular c s := by
  have B := P2123.borel
  have hQ : P560.Quality := P1692.Gap3_of h1 h3 ⟨P1578.Gap1_of, P1579.Gap2_of⟩
  obtain ⟨R, mR, r1, r2⟩ := P560.reached (p := p) (Or.inl h.1) h.2.1.1 h.2.2.2 B.cut B.block h1 h3 (P1691.Gap2_of h1 h3) hQ hc
  have r3 := (ae_allCharts p c _).1 r2 bound
  have j1 := P591.scales_nice.borel
  have j2 := P591.scales_nice.second
  have j3 := P591.scales_nice.metric
  have j4 : StandardBorelSpace (ChartCut c) := P591.cut_standard c
  have fin : IsFiniteMeasure (limitChartMeasure p c bound) := (h.2.2.2.2.2 c bound).2.1
  have mF : Measurable (P560.limitTreeCut p L c) := (h.1.1.2.2.1.2.1.comp measurable_fst).prodMk (h.2.2.2.2.1 c)
  have mf : Measurable fun v : S12.PrimaryInput × ChartCut c => v.2.1 := measurable_snd.fst
  have key := P615.ae_map_good (μ := (limitChartMeasure p c bound).map (P560.limitTreeCut p L c)) mf mR
    ((ae_map_iff mF.aemeasurable mR).2 r3) (P := Regular c) fun v hv => by
      obtain ⟨P, x, m, r⟩ := r1 v hv
      exact regular_of_run r
  rwa [Measure.map_map mf mF] at key

end CriticalFK.P2168
#print axioms CriticalFK.P2168.regular_ae
