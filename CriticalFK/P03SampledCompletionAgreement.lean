import CriticalFK.P03NormalizedSphere
import CriticalFK.P03SphereDense
import CriticalFK.P03SamplingBridge

/-! The completed normalized metric respects fresh-area resampling. -/
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open scoped ENNReal
namespace CriticalFK.P03
open ST2 S02

def spherePullback (f : Sphere ≃ₜ Sphere) (c : SphereDistance) : SphereDistance :=
  c.comp ⟨fun xy => (f xy.1, f xy.2),
    (f.continuous.comp continuous_fst).prodMk (f.continuous.comp continuous_snd)⟩

theorem sampled_completion_covariance
    (ξ : Ioi (0 : ℝ)) (D : DGMetric) (sp : State × (Fin 3 → Sphere))
    (hp : Function.Injective (trackedPoint sp.2))
    (hm : SampledRegularData ξ D sp) (hc : SampledCovarianceAt ξ D sp)
    (c d : SphereDistance) (hc' : ExtendsRegular ξ D sp.1.1 c)
    (hd' : ExtendsRegular ξ D (resampledState sp.1 sp.2).1 d) :
    d = spherePullback (normalizingMap sp.2) c := by
  let f := normalizingMap sp.2
  let F := f ⁻¹' range (trackedPoint sp.2)
  apply sphereDistance_eq_off_finite d _ F
    ((finite_range (trackedPoint sp.2)).preimage f.injective.injOn)
  intro x hx y hy
  have hx' : f x ∉ range (trackedPoint sp.2) := hx
  have hy' : f y ∉ range (trackedPoint sp.2) := hy
  obtain ⟨u, hu⟩ := tracked_complement_subset_chart sp.2 hp
    originalTriple originalTriple_injective hx'
  obtain ⟨v, hv⟩ := tracked_complement_subset_chart sp.2 hp
    originalTriple originalTriple_injective hy'
  obtain ⟨r, hr⟩ := tracked_complement_subset_chart sp.2 hp
    freshTriple freshTriple_injective hx'
  obtain ⟨s, hs⟩ := tracked_complement_subset_chart sp.2 hp
    freshTriple freshTriple_injective hy'
  have hu' : pt (u : ℂ) = f x := by
    simpa only [sampledRegularChart, sampledChart_original, Homeomorph.refl_apply, id_eq] using hu
  have hv' : pt (v : ℂ) = f y := by
    simpa only [sampledRegularChart, sampledChart_original, Homeomorph.refl_apply, id_eq] using hv
  have hr' : pt (r : ℂ) = x := by
    apply f.injective
    simpa only [sampledRegularChart, sampledChart_fresh] using hr
  have hs' : pt (s : ℂ) = y := by
    apply f.injective
    simpa only [sampledRegularChart, sampledChart_fresh] using hs
  have he := sampled_overlap_distances ξ D sp hp hm hc originalTriple freshTriple
    originalTriple_injective freshTriple_injective u v r s
    (by rwa [hu]) (by rwa [hv]) (hu.trans hr.symm) (hv.trans hs.symm)
  have her : P46.sampledField freshTriple sp = restrictField S01.sampledPlaneWindow
      (localField 2 (resampledState sp.1 sp.2).1) := by
    change restrictField _ (localField 2 (recoordinate 2 sp.1.1
      (sampledChart sp.2 freshTriple))) = _
    rw [sampledChart_fresh]
    rfl
  rw [sampled_original_field, her, ← hc'.2 u v, ← hd'.2 r s,
    hu', hv', hr', hs'] at he
  change d (x, y) = c (f x, f y)
  have ht := congrArg ENNReal.toReal he.symm
  simpa only [ENNReal.toReal_ofReal (sphereDistance_nonneg hc'.1 _ _),
    ENNReal.toReal_ofReal (sphereDistance_nonneg hd'.1 _ _)] using ht

theorem ae_regular_completion_resampled
    (h6 : S01.P2_6) (h9 : S01.P2_9) (h10 : S02.L2_10)
    (hcov : S02.C2_15_sample_covariance)
    (ξ : Ioi (0 : ℝ)) (D : DGMetric) (hD : IsCriticalDG ξ D)
    (M : HMinusOne → SphereDistance)
    (hM : ∀ᵐ s ∂(Pcrit : Measure State), ExtendsRegular ξ D s.1 (M s.1)) :
    ∀ᵐ sp ∂stateAndMarks Pcrit, ∀ x y : Sphere,
      M (resampledState sp.1 sp.2).1 (x, y) =
        M sp.1.1 (normalizingMap sp.2 x, normalizingMap sp.2 y) := by
  have hfirst := hM
  rw [← P46.stateAndFiniteMarks_map_fst 3] at hfirst
  rw [stateAndMarks_eq_finite]
  filter_upwards [ae_of_ae_map measurable_fst.aemeasurable hfirst,
    ae_resampled_state h6 hM, ae_sampledRegularData h6 h9 h10 ξ D hD 3,
    P46.stateAndFiniteMarks_distinct h9 3, hcov ξ D hD 3]
    with sp ho hn hm hp hc x y
  exact congrArg (fun c : SphereDistance => c (x, y))
    (sampled_completion_covariance ξ D sp hp hm hc _ _ ho hn)

end CriticalFK.P03
