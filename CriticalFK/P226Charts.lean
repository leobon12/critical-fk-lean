import CriticalFK.S11DefsMatching
import IGBlueprint.Lib.Hydro
import IGBlueprint.Lib.N60_4FinJor
import IGBlueprint.Lib.N17_1FinScale
import IGBlueprint.Lib.N25_6LandExt

/-! Jordan chart checks for P6.13. A `ChordChart` only asks for a continuous
extension. The Jordan hypothesis makes every such extension injective on
the closed half-plane, including the target at infinity. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped Classical

namespace CriticalFK.P226

theorem jordan_strip_exists {U : Window} (hU : S10.IsJordanWindow U) :
    ∃ (g : SphereMap) (a b : Sph), StripChart g (onSphere U) a b := by
  obtain ⟨F, hF, hFi⟩ := hU.1
  obtain ⟨g, a, b, hg⟩ := N43_4Fin.exists_strip
  have e : onSphere dWin = disc := by
    show pt '' (interior D) = pt '' D
    rw [show interior D = D from Metric.isOpen_ball.interior_eq]
  rw [e] at hg
  have h1 := N47_2Fin.strip_after hg
    (fun h => N47_2Fin.pole_cdisc (subset_closure h)) hF.2 hFi fun z hz => by
      have h2 : F (pt z) ≠ pole := by
        intro he
        obtain ⟨w, _, hw⟩ := he ▸ hF.1.2.2.1.mapsTo hz
        exact OnePoint.coe_ne_infty w hw
      exact ⟨h2, hF.1.2.2.2.2 z hz h2⟩
  rw [hF.1.2.2.1.image_eq] at h1
  exact ⟨_, _, _, h1⟩

/-- The factorization argument is the finite-image version of the argument
in `MoT.S28C1.chart_factor`; no assumption that the image lies in the upper
half-plane is needed. -/
theorem finite_chart_factor {U : Window} {F G : SphereMap} {x y : Sph}
    (hF : Extended F half (onSphere U)) (hG : StripChart G (onSphere U) x y) :
    ∃ S : Sph ≃ₜ Sph, MapsTo S (closure half) (closure half) ∧
      ∀ z ∈ closure half, F z = G (S z) := by
  have hc := Hydro.isConformalBijection_localCoord hF.1
  have hv : ∀ z ∈ H, pt (localCoord F z) = F (pt z) := by
    intro z hz
    obtain ⟨w, _, hw⟩ := hF.1.2.2.1.mapsTo ⟨z, hz, rfl⟩
    change pt (value (F (pt z))) = F (pt z)
    rw [← hw]
    rfl
  obtain ⟨a, b, c, d, hdet, hM⟩ := N17_1Fin.exists_mobius hG hc.1 hc.2
  obtain ⟨S, hS⟩ := N25_6Land.mob_homeo hdet
  have hSh : MapsTo S half half := by
    rintro _ ⟨z, hz, rfl⟩
    rw [hS z hz]
    exact ⟨_, QuantumZipper.CA.realMobius_mem_H hdet hz, rfl⟩
  have hSc : MapsTo S (closure half) (closure half) := hSh.closure S.continuous
  refine ⟨S, hSc, ?_⟩
  have he : EqOn F (G ∘ S) (closure half) := by
    refine EqOn.of_subset_closure (s := half) ?_ hF.2
      (hG.1.1.2.comp S.continuous.continuousOn hSc) subset_closure subset_rfl
    rintro _ ⟨z, hz, rfl⟩
    show F (pt z) = G (S (pt z))
    rw [hS z hz, ← hM z hz, hv z hz]
  exact he

theorem jordan_chordChart_inj {U : Window} {f : SphereMap} {x y : Sph}
    (hU : S10.IsJordanWindow U) (hf : ChordChart f (onSphere U) x y) :
    InjOn f (closure half) := by
  obtain ⟨g, a, b, hg⟩ := jordan_strip_exists hU
  obtain ⟨S, hS, he⟩ := finite_chart_factor hf.1 hg
  intro z hz w hw h
  rw [he z hz, he w hw] at h
  exact S.injective (hg.2 (hS hz) (hS hw) h)

#print axioms jordan_chordChart_inj

end CriticalFK.P226
