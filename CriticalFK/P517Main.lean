import CriticalFK.P517Transfer
import CriticalFK.P517Orient
import CriticalFK.P517Limit
import CriticalFK.P517Companion

/-! P517: the five statements on the actual experiment (pp. 148-150, 180). -/
noncomputable section
open MeasureTheory Filter Set Topology
namespace CriticalFK.P517

theorem U8_5d_of : CriticalFK.I01.U8_5d := by
  intro Ω _ x hx
  have := hx.1.2.1
  exact S16_U8_5d_of.2 Ω x.law x.coordinate x.finiteMarks x.marks hx.2.1

theorem P8_5_of (hc : CriticalFK.S02.CLE4SphereLaw) : CriticalFK.I01.P8_5 := by
  have he := P352.U8_5e_of hc
  refine ⟨?_, he.2⟩
  intro Ω _ x hx
  filter_upwards [U8_5d_of Ω x hx] with ω hω
  exact ⟨hω.1, hω.2, he.1 _ _ hω.1⟩

theorem CompanionIdentification_of (hc : CriticalFK.S02.CLE4SphereLaw) :
    CriticalFK.I01.CompanionIdentification := by
  intro Ω _ x hx ξ D hD c
  exact ⟨hasMarginals x hx.1 ξ D hD c,
    companions_of hc x hx.1 ((U8_5d_of Ω x hx).mono fun ω h => h.1) D c⟩

end CriticalFK.P517

#print axioms CriticalFK.P517.ExactMarksOrientation_of
#print axioms CriticalFK.P517.ExactChartBorel_of
#print axioms CriticalFK.P517.S16_U8_5d_of
#print axioms CriticalFK.P517.U8_5d_of
#print axioms CriticalFK.P517.P8_5_of
#print axioms CriticalFK.P517.CompanionIdentification_of
#print axioms CriticalFK.I01.CompanionIdentification
#print axioms CriticalFK.I01.P8_5
