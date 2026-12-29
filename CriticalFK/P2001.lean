import CriticalFK.P1948Plan
import CriticalFK.P2001Sample
import CriticalFK.P1468
import CriticalFK.P1469
import CriticalFK.P551Final

/-! P2001: **`P1948.Gap3`**, from `block_is_disk` at almost every sample. -/
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2001
open I01 P1432 P1587 P1768

/-- **`P1948.Gap3`.** -/
theorem Gap3_of (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) (hC : CriticalFK.S02.T1_1) (h9 : CriticalFK.S08.P5_9) :
    CriticalFK.P1948.Gap3 := by
  intro Ω _ x T F L hx c hsep b hb K U a _
  obtain ⟨i,hi⟩ := hb
  have hp : IsMarkedPrimaryExtraction x.primary := P599.marked_of_surface .free x hx.1
  have hstable : ∀ᵐ z ∂allChartMeasure x.primary c, z ∈ ⋃ bound, stableChartEvent x.primary c bound :=
    ae_restrict_mem₀ (NullMeasurableSet.iUnion fun bound => (hx.2.2.2.2.2.1.2.2 c bound).1)
  filter_upwards [cut_limit (P1468.Gap1_of h1 h3) (P1469.Gap2_of h1 h3) P551.ChartCutBorel_of P551.BlockReadoutBorel_of hx hsep, hstable,
    ae_fst (P1761.sound_ae h1 h3 hC h9 hx.1), ae_fst (core_subset hp.1), ae_fst hp.1.2.2.2.2.1, ae_fst hp.1.2.2.2.2.2.2.1,
    ae_fst (P1761.coresAreSides h1 h3 hC h9 Ω x hx.1), ae_fst (outsideStaysOut h1 h3 hC h9 Ω x hx.1)]
    with z hcut hst H hsub hm hcell hside hout hD _ _ he hpl
  obtain ⟨bound,hst⟩ := mem_iUnion.1 hst
  obtain ⟨d1,d2,p,d3,d4,d5,d6,-⟩ := hD
  exact block_is_disk hi H hsub hm hcell.1 hside hout (Eventually.mono hst fun j hj => hj.2) hcut ⟨d1,d2,p,d3,d4,d5,d6⟩ he hpl

end CriticalFK.P2001
#print axioms CriticalFK.P2001.Gap3_of
