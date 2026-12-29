import CriticalFK.P54DerivativeLimit
import CriticalFK.P54DerivativeIntegrable
import CriticalFK.P54SphereCovariance
import CriticalFK.P54NonDirac
import CriticalFK.P54Resampling

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P54
open S01

theorem sphereArea_derivative (h26 : S01.P2_6) (hends : S01.P2_6_ends)
    (h22 : S01.L2_2) (hc : S01.U2_5_DerivativeCylinder)
    (hloc : LocalAC sampledPlaneWindow sampledPlaneLaw) :
    ST2.DerivativeNormalization ST2.Pcrit sphereArea where
  measurable_approximants := fun φ _ ε _ =>
    ((measurable_derivativeTest ε φ).comp continuous_fst.measurable).aemeasurable
  integrable_approximants := fun φ hφ ε hε =>
    derivative_approximants_integrable h26 hends h22 φ hφ.1 ε hε
  measurable_limit := fun φ hφ =>
    ((measurable_sphereArea_integral φ hφ.1).comp continuous_fst.measurable).aemeasurable
  convergence := derivativeTest_convergence h26 hends h22 hc hloc

theorem sphereArea_realization (h26 : S01.P2_6) (hends : S01.P2_6_ends)
    (h22 : S01.L2_2) (hc : S01.U2_5_DerivativeCylinder) (hcov : S01.E2_2)
    (hr : S01.U2_4_Resampling) (hloc : LocalAC sampledPlaneWindow sampledPlaneLaw) :
    ST2.AreaRealization ST2.Pcrit sphereArea := by
  have he := sphereArea_equals_nu h26 hends h22 hc hloc
  refine ⟨measurable_sphereArea, he, sphereArea_derivative h26 hends h22 hc hloc,
    ?_, ?_, ?_, sphereArea_coordinate_rule h26 hends h22 hc hcov hloc,
    resampled_area_of_equals hr he⟩
  · filter_upwards [he, critical_no_atoms_of hr] with s hs hn
    rwa [hs]
  · filter_upwards [he, critical_full_support_of h26 h22] with s hs hp
    rwa [hs]
  · filter_upwards [he] with s hs
    rw [hs, measure_univ]

theorem P2_9_of (h26 : CriticalFK.S01.P2_6) (hends : CriticalFK.S01.P2_6_ends)
    (h28 : CriticalFK.S01.L2_8) (h22 : CriticalFK.S01.L2_2)
    (hc : CriticalFK.S01.U2_5_DerivativeCylinder) : CriticalFK.S01.P2_9 := by
  have hcov : S01.E2_2 := P53.E2_2_of h22
  have hr : S01.U2_4_Resampling := h26.2.2.2.2.2.2.2
  have hloc := sampledPlane_localAC_of h26 hends h22 h28
  have hA := criticalArea_of_exists
    ⟨sphereArea, sphereArea_realization h26 hends h22 hc hcov hr hloc⟩
  refine ⟨hloc, hA, fieldMarginal_nonDirac_of_localAC hloc,
    nondegenerate_of_localAC hloc, ?_, sampled_fixed_chart hcov hloc⟩
  filter_upwards [puncturedArea_equals_nu h26 hends h22 hc, hA.equals_nu, hA.no_atoms]
    with s hp he hn
  change puncturedArea s.1 = (ST2.criticalArea s.1).restrict ST2.punctured
  rw [hp, ← he]
  symm
  apply Measure.restrict_eq_self_of_ae_mem
  letI : NullSingletonClass (ST2.criticalArea s.1) := ⟨hn⟩
  exact measure_eq_zero_iff_ae_notMem.mp ((Set.finite_range ST2.standardMarks).measure_zero _)

end CriticalFK.P54
