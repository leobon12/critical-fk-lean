import CriticalFK.P607Fiber
import CriticalFK.P610Meas
import CriticalFK.P467Beads

/-! Borel representatives for the covering event and transfer to an area mark. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal Classical
namespace CriticalFK.P607
open S44 S49

theorem cover_borel (c2 : CriticalFK.S41.C2) :
    ∃ B : Set Duo, MeasurableSet B ∧ (∀ᵐ x ∂duoLaw, x ∈ B) ∧
      ∃ V : Set MDuo, MeasurableSet V ∧
        ∀ x ∈ B, ∀ z, (∃ j : Side × List ℕ, (x,z) ∈ At j.1 j.2) ↔ (x,z) ∈ V := by
  have one (j : Side × List ℕ) :
      ∃ B : Set Duo, MeasurableSet B ∧ (∀ᵐ x ∂duoLaw, x ∈ B) ∧
        ∃ V : Set MDuo, MeasurableSet V ∧ ∀ x ∈ B, ∀ z, (x,z) ∈ At j.1 j.2 ↔ (x,z) ∈ V := by
    by_cases hn : j.2 = []
    · refine ⟨univ, MeasurableSet.univ, ae_of_all _ fun _ => mem_univ _, ∅,
        MeasurableSet.empty, ?_⟩
      intro x _ z
      simp [At, hn, cell]
    · obtain ⟨B,mB,aB,V,mV,f,mf,e,_⟩ := P610.cell_borel P467.c1_holds c2 j.1 hn
      exact ⟨B,mB,aB,V,mV,e⟩
  choose B mB aB V mV e using one
  refine ⟨⋂ j, B j, MeasurableSet.iInter mB, ?_, ⋃ j, V j, MeasurableSet.iUnion mV, ?_⟩
  · exact (ae_all_iff.2 aB).mono fun x hx => mem_iInter.2 hx
  · intro x hx z
    simp only [mem_iUnion]
    exact exists_congr fun j => e j x (mem_iInter.1 hx j) z

theorem area_cover_of_points (c2 : CriticalFK.S41.C2)
    (hc : ∀ᵐ h ∂S41.D2, ∀ z ∈ H, ∀ᵐ ψ ∂gffLaw hWin (fun _ => 0),
      ∃ j : Side × List ℕ, ((h,ψ),z) ∈ At j.1 j.2) :
    ∀ᵐ p ∂markedLaw, ∃ j : Side × List ℕ, p ∈ At j.1 j.2 := by
  obtain ⟨B,mB,aB,V,mV,e⟩ := cover_borel c2
  have aBh : ∀ᵐ h ∂S41.D2, ∀ᵐ ψ ∂gffLaw hWin (fun _ => 0), (h,ψ) ∈ B :=
    Measure.ae_ae_of_ae_prod aB
  have hV : ∀ᵐ p ∂markedLaw, p ∈ V := by
    apply ae_mark_of_points mV
    filter_upwards [hc,aBh] with h hh hb
    intro z hz
    filter_upwards [hh z hz,hb] with ψ hψ hB
    exact (e (h,ψ) hB z).1 hψ
  filter_upwards [hV,ae_mark aB] with p hp hB
  exact (e p.1 hB p.2).2 hp

theorem reach_of_points (c2 : CriticalFK.S41.C2)
    (hc : ∀ᵐ h ∂S41.D2, ∀ z ∈ H, ∀ᵐ ψ ∂gffLaw hWin (fun _ => 0),
      ∃ j : Side × List ℕ, ((h,ψ),z) ∈ At j.1 j.2) : CriticalFK.S49.E2_reach := by
  filter_upwards [area_cover_of_points c2 hc, ae_mark (P467.Q14_beads_of c2).1] with p hp hg
  exact reach_of_cover hg hp

end CriticalFK.P607
#print axioms CriticalFK.P607.reach_of_points
