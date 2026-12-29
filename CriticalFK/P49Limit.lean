import CriticalFK.P49SubcriticalLaw
import CriticalFK.P49Stationarity
import CriticalFK.P49LimitSelection

noncomputable section
open MeasureTheory Filter Topology
namespace CriticalFK.P49
open ST2 S01

theorem subcriticalLaw_converges_cylinder (h : CriticalFK.ST2.SubcriticalSetupAll)
    (h23 : CriticalFK.S01.L2_3) (h25 : CriticalFK.S01.L2_5)
    (hE : CriticalFK.S01.E2_5) (hS : CriticalFK.S01.U2_4_Scalar)
    (hP : CriticalFK.S01.U2_4_Pullback) :
    ConvergesInLaw subcriticalLaw (probabilityVersion cylinderLimitLaw) := by
  apply (tilted_normalizedLaw_tendsto h23 h25 hE hS hP).congr'
  filter_upwards [subcriticalLaw_tilted_eventually h h23 hS hP] with γ hγ
  apply Subtype.ext
  change _ = (subcriticalLaw γ : Measure State)
  rw [← hγ]
  exact probabilityVersion_exact (subcriticalLaw γ : Measure State) inferInstance

theorem P2_6_of (h : CriticalFK.ST2.SubcriticalSetupAll)
    (h23 : CriticalFK.S01.L2_3) (h25 : CriticalFK.S01.L2_5)
    (hE : CriticalFK.S01.E2_5) (hS : CriticalFK.S01.U2_4_Scalar)
    (hP : CriticalFK.S01.U2_4_Pullback) : CriticalFK.S01.P2_6 := by
  have hc := subcriticalLaw_converges_cylinder h h23 h25 hE hS hP
  have he := limit_eq_Pcrit hc
  refine ⟨h, tripleSampleLaw_probability_of hE, tripleMarkedState_aemeasurable_of hE,
    tripleSampleLaw_marks_of hE,
    cylinderLimitLaw_eq_Pcrit (cylinderLimitLaw_probability_of hE) hc,
    ?_, fun _ hL => limit_eq_Pcrit hL, ?_⟩
  · exact he ▸ hc
  · exact he ▸ cylinderLimitLaw_resamplingInvariant hE hP

end CriticalFK.P49
