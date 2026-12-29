import CriticalFK.P54SphereReader
import CriticalFK.P54MobiusWindows

/-! Fixed Möbius covariance of the Borel sphere area reader. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P54
open S01 MoT.S03S2

theorem map_chart_to_sphere {f : ST2.Sphere ≃ₜ ST2.Sphere} (hf : ST2.IsMobius f)
    {μ ν : Measure ℂ} (hs : μ (points (mobiusTarget f))ᶜ = 0)
    (he : μ.map (chartRead f false false) = ν) :
    μ.map pt = (ν.map pt).map f.symm := by
  rw [← he, Measure.map_map P49.measurable_pt (measurable_mobiusRead f hf),
    Measure.map_map f.symm.continuous.measurable
      (P49.measurable_pt.comp (measurable_mobiusRead f hf))]
  apply Measure.map_congr
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hs] with z hz
  change pt z = f.symm (pt (chartRead f false false z))
  rw [mobiusRead_point (not_not.mp hz), f.symm_apply_apply]

theorem sphereArea_mobius_pathwise (f : ST2.Sphere ≃ₜ ST2.Sphere) (hf : ST2.IsMobius f)
    (s : ST2.State)
    (hg : GoodChaos sampledPlaneWindow
      (criticalChaos (restrictField sampledPlaneWindow (ST2.localField 2 s.1))))
    (he : puncturedArea s.1 = (s.2 : Measure ST2.Sphere))
    (hv : GoodChaos (mobiusTarget f)
      (criticalChaos (MoT.chg 2 (mobiusTarget f) (chartRead f false false)
        (restrictField (mobiusSource f) (ST2.localField 2 s.1)))))
    (hcov : (criticalChaos (MoT.chg 2 (mobiusTarget f) (chartRead f false false)
        (restrictField (mobiusSource f) (ST2.localField 2 s.1)))).map (chartRead f false false) =
      criticalChaos (restrictField (mobiusSource f) (ST2.localField 2 s.1))) :
    sphereArea (ST2.recoordinate 2 s.1 f) = (sphereArea s.1).map f.symm := by
  have hn := sampledChaos_nonzero he
  have hU := criticalChaos_restrict_nonzero (mobiusSource_sampled f) hn
  rw [rest_rest (mobiusSource_sampled f) le_top,
    restrict_cofinite_eq hg.2.1 (mobiusSource_cofinite f)] at hU
  have hV := mobiusRead_field f hf s.1
  rw [← hV] at hv hcov
  have hnV : criticalChaos (restrictField (mobiusTarget f)
      (ST2.localField 2 (ST2.recoordinate 2 s.1 f))) ≠ 0 := by
    intro hz
    rw [hz, Measure.map_zero, hU] at hcov
    exact hn hcov.symm
  change (gluedArea (ST2.localField 2 (ST2.recoordinate 2 s.1 f))).map pt = _
  rw [gluedArea_cofinite (mobiusTarget_cofinite f) hv hnV,
    sphereArea_eq_punctured hg he]
  rw [hU] at hcov
  exact map_chart_to_sphere hf hv.1.1 hcov

theorem sphereArea_coordinate_rule (h26 : S01.P2_6) (hends : S01.P2_6_ends)
    (h22 : S01.L2_2) (hc : S01.U2_5_DerivativeCylinder) (hcov : S01.E2_2)
    (hloc : LocalAC sampledPlaneWindow sampledPlaneLaw)
    (f : ST2.Sphere ≃ₜ ST2.Sphere) (hf : ST2.IsMobius f) :
    ∀ᵐ s ∂(ST2.Pcrit : Measure ST2.State),
      sphereArea (ST2.recoordinate 2 s.1 f) = (sphereArea s.1).map f.symm := by
  filter_upwards [sampled_goodChaos h22 hloc, puncturedArea_equals_nu h26 hends h22 hc,
    sampled_goodChaos_chg h22 hloc _ _ (mobiusSource_sampled f) _ (mobiusRead_conf f hf),
    sampled_fixed_chart hcov hloc _ _ (mobiusSource_sampled f) _ (mobiusRead_conf f hf)]
    with s hg he hv hcov
  exact sphereArea_mobius_pathwise f hf s hg he hv hcov

end CriticalFK.P54
