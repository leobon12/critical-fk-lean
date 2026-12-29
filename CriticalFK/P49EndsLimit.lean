import CriticalFK.P49EndsSubcritical
import CriticalFK.P49ThreeConvergenceFactor

noncomputable section
open MeasureTheory Filter Topology
namespace CriticalFK.P49
open ST2 S01

theorem P2_6_ends_of (hD : CriticalFK.S33.EndsAreSamples)
    (h : CriticalFK.S01.P2_6) (h23 : CriticalFK.S01.L2_3)
    (h25 : CriticalFK.S01.L2_5) (hE : CriticalFK.S01.E2_5)
    (hS : CriticalFK.S01.U2_4_Scalar) (hP : CriticalFK.S01.U2_4_Pullback) :
    CriticalFK.S01.P2_6_ends := by
  have hc : ConvergesInLaw subcriticalLaw
      (probabilityVersion (endSampleLaw.map endMarkedState)) := by
    apply (tilted_endLaw_tendsto h23 h25 hE hS hP).congr'
    filter_upwards [subcriticalLaw_ends_tilted_eventually hD h h23 hS hP] with γ hγ
    apply Subtype.ext
    change _ = (subcriticalLaw γ : Measure State)
    rw [← hγ]
    exact probabilityVersion_exact (subcriticalLaw γ : Measure State) inferInstance
  have hm := endMarkedState_aemeasurable_of hE hP
  have hp := endSampleLaw_probability_of hE
  have hp' : IsProbabilityMeasure (endSampleLaw.map endMarkedState) :=
    (Measure.isProbabilityMeasure_map_iff hm).mpr hp
  refine ⟨hp, hm, endSampleLaw_avoids_ends_of hE, ?_⟩
  have he := congrArg (fun P : Law => (P : Measure State))
    (limit_unique hc h.2.2.2.2.2.1)
  exact (probabilityVersion_exact _ hp').symm.trans he

end CriticalFK.P49
