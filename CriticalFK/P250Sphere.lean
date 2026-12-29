import CriticalFK.S02StatementsCompatibility
import CriticalFK.P54Consequences
import CriticalFK.P40CircleVersion
import CriticalFK.P03RegularChart

noncomputable section
open MeasureTheory Set Filter Topology Metric IGBlueprint
open scoped Classical
namespace CriticalFK.P250
open S01

theorem circle_bridge_eventually {P : Measure PlaneField} {U : Window}
    (hAC : LocalAC U (P.map (restrictField U)))
    {K : Set ℂ} (hK : IsCompact K) (hKU : K ⊆ points U) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ᵐ h ∂P, ∀ z ∈ K,
      quantumCircle (restrictField U h) z ε = LQGMetric.circleAvg h ε z := by
  obtain ⟨V, ρ, hcover, hac⟩ := hAC
  have hv (n : ℕ) : V n ≤ U := by
    intro z hz
    change z ∈ points U
    rw [hcover]
    exact mem_iUnion.mpr ⟨n, hz⟩
  have hn (n : ℕ) : ∀ᵐ h ∂P, (points (V n)).Nonempty →
      P40.PinnedCircleGood (V n) (ρ n) (pin (ρ n) (restrictField (V n) h)) := by
    by_cases hne : (points (V n)).Nonempty
    · exact (P40.localAC_pinnedCircleGood (hac n hne).1).mono fun _ hh _ => hh
    · exact ae_of_all _ fun _ hh => False.elim (hne hh)
  obtain ⟨δ, hδ, hballs⟩ := lebesgue_number_lemma_of_metric hK
    (fun n => (V n).isOpen) (hKU.trans hcover.subset)
  filter_upwards [self_mem_nhdsWithin,
    (nhdsWithin_le_nhds (s := Ioi (0 : ℝ))) (eventually_lt_nhds hδ)] with ε hε hεδ
  filter_upwards [ae_all_iff.mpr hn] with h hh
  intro z hz
  obtain ⟨n, hball⟩ := hballs z hz
  obtain ⟨H, hH, he⟩ := hh n ⟨z, hball (mem_ball_self hδ)⟩
  exact P40.circle_eq_of_pin (hv n) (ρ n) he.symm hH hε
    ((closedBall_subset_ball hεδ).trans hball)

theorem sphere_area_bridge (hL : S01.L2_2) (hP : S01.P2_9)
    (U : Window) (hreg : U ≤ sampledPlaneWindow)
    (hsub : pt '' (U : Set ℂ) ⊆ ST2.punctured) :
    ∀ᵐ s ∂(ST2.Pcrit : Measure ST2.State),
      (criticalChaos (restrictField U (ST2.localField 2 s.1))).map pt =
        (ST2.criticalArea s.1).restrict (pt '' (U : Set ℂ)) := by
  have hmpt : MeasurableEmbedding (pt : ℂ → ST2.Sphere) :=
    OnePoint.isOpenEmbedding_coe.measurableEmbedding
  filter_upwards [P54.sampled_restriction hL hP.1 U hreg,
      hP.2.2.2.2.1] with s hs ha
  rw [hs]
  change ((criticalChaos (restrictField sampledPlaneWindow
    (ST2.localField 2 s.1))).restrict (U : Set ℂ)).map pt = _
  have hmap := hmpt.restrict_map
    (criticalChaos (restrictField sampledPlaneWindow (ST2.localField 2 s.1)))
    (pt '' (U : Set ℂ))
  rw [preimage_image_eq _ hmpt.injective] at hmap
  rw [← hmap, ha, Measure.restrict_restrict
    (hmpt.measurableSet_image.mpr U.isOpen.measurableSet), inter_eq_left.mpr hsub]

theorem sphere_plane_localAC (hP : S01.P2_9) (U : Window)
    (hreg : U ≤ sampledPlaneWindow) : LocalAC U
      (((ST2.Pcrit : Measure ST2.State).map
        (fun s => ST2.localField 2 s.1)).map (restrictField U)) := by
  have hF : Measurable (fun s : ST2.State => ST2.localField 2 s.1) :=
    (P11.measurable_localField 2).comp continuous_fst.measurable
  rw [Measure.map_map (Lib.N2_3R.measurable_restrictField le_top) hF]
  have h := P54.localAC_restrict hP.1 U hreg
  rw [P54.restricted_sampledPlaneLaw U hreg] at h
  exact h

theorem sphere_density_bridge (hP : S01.P2_9) (U : Window)
    (hreg : U ≤ sampledPlaneWindow) (K : Set ℂ) (hK : IsCompact K)
    (hKU : K ⊆ points U) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ᵐ s ∂(ST2.Pcrit : Measure ST2.State), ∀ z ∈ K,
      S02.signedDensity (restrictField U (ST2.localField 2 s.1)) ε z =
        ST2.derivativeDensity (ST2.localField 2 s.1) ε z := by
  have hF : Measurable (fun s : ST2.State => ST2.localField 2 s.1) :=
    (P11.measurable_localField 2).comp continuous_fst.measurable
  filter_upwards [circle_bridge_eventually (sphere_plane_localAC hP U hreg) hK hKU] with ε he
  filter_upwards [ae_of_ae_map hF.aemeasurable he] with s hs
  intro z hz
  simp only [S02.signedDensity, ST2.derivativeDensity, hs z hz]

theorem SphereSignedBridge_of (hL : S01.L2_2) (hP : S01.P2_9) :
    S02.SphereSignedBridge := by
  intro U hU
  have hreg : U ≤ sampledPlaneWindow := by
    intro z hz
    apply (P03.pt_mem_punctured_iff_regular z).mp
    exact hU.2 ⟨z, subset_closure hz, rfl⟩
  have hsub : pt '' (U : Set ℂ) ⊆ ST2.punctured := by
    rintro _ ⟨z, hz, rfl⟩
    exact hU.2 ⟨z, subset_closure hz, rfl⟩
  exact ⟨sphere_area_bridge hL hP U hreg hsub, sphere_density_bridge hP U hreg⟩

#print axioms SphereSignedBridge_of
end CriticalFK.P250
