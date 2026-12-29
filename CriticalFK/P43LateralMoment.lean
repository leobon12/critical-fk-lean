import CriticalFK.P43LateralBasic
import IGBlueprint.Lib.N29_7MeanField
import MoT.S03J1A
import Mathlib.Probability.Distributions.Gaussian.Fernique

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical

namespace CriticalFK.P43
open ST2 S01

/-- The test functions are dense in the completed round energy space. -/
theorem hOneTest_dense (v : HOne) :
    ∃ φ : ℕ → PlaneTest, Tendsto (fun n => hOneTest (φ n)) atTop (𝓝 v) := by
  let A : PlaneTest →ₗ[ℝ] JetSpace :=
    hOneSubmodule.subtype.comp P10.hOneTestCLM.toLinearMap
  have hA (φ : PlaneTest) : A φ = jetLp φ := by
    change (P10.hOneTestCLM φ : JetSpace) = _
    rw [P10.hOneTestCLM_apply]
    rfl
  have hr : range jetLp = (A.range : Set JetSpace) := by
    ext x
    change (∃ φ, jetLp φ = x) ↔ ∃ φ, A φ = x
    simp only [hA]
  have hv : (v : JetSpace) ∈ closure (range jetLp) := by
    have := v.property
    change (v : JetSpace) ∈ closure (↑(Submodule.span ℝ (range jetLp)) : Set JetSpace) at this
    simpa only [hr, Submodule.span_eq] using this
  obtain ⟨x, hx, ht⟩ := mem_closure_iff_seq_limit.1 hv
  choose φ hφ using hx
  refine ⟨φ, tendsto_subtype_rng.2 ?_⟩
  exact ht.congr (fun n => (hφ n).symm)

/-- Every functional on the real Hilbert dual is evaluation at an energy vector. -/
theorem dual_is_evaluation (L : HMinusOne →L[ℝ] ℝ) :
    ∃ v : HOne, ∀ H : HMinusOne, L H = H v := by
  let e := InnerProductSpace.toDual ℝ HOne
  let v := e.symm (L.comp e.toContinuousLinearEquiv.toContinuousLinearMap)
  refine ⟨v, fun H => ?_⟩
  have h1 : inner ℝ v (e.symm H) = L H := by
    rw [InnerProductSpace.toDual_symm_apply]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      LinearIsometryEquiv.coe_toContinuousLinearEquiv, e.apply_symm_apply]
  have h2 : inner ℝ (e.symm H) v = H v := InnerProductSpace.toDual_symm_apply
  rw [← h1, real_inner_comm, h2]

def roundLateralLaw : Measure HMinusOne := lateralLaw.map (scalarize 0)

instance lateral_probability : IsProbabilityMeasure lateralLaw :=
  (MoT.S03F1.isGauss_id.2 lateral_gaussian).prob

instance roundLateral_probability : IsProbabilityMeasure roundLateralLaw :=
  inferInstanceAs (IsProbabilityMeasure (lateralLaw.map (scalarize 0)))

theorem roundLateral_test_law (φ : PlaneTest) :
    roundLateralLaw.map (fun H => H (hOneTest φ)) =
      gaussianReal 0 (MoT.S03F1.pair MoT.latC (P11.groundTest φ) (P11.groundTest φ)).toNNReal := by
  have he : Measurable (fun H : HMinusOne => H (hOneTest φ)) :=
    (ContinuousLinearMap.apply ℝ ℝ (hOneTest φ)).continuous.measurable
  change (lateralLaw.map (scalarize 0)).map _ = _
  rw [Measure.map_map he (P11.measurable_scalarize 0)]
  change lateralLaw.map (fun h => (scalarize 0 h) (hOneTest φ)) = _
  have ha : (fun h => (scalarize 0 h) (hOneTest φ)) =ᵐ[lateralLaw]
      (fun h => h (P11.groundTest φ)) := by
    filter_upwards [lateral_represents] with h hh
    simpa only [P11.divided_groundTest] using (hh (P11.groundTest φ)).symm
  rw [Measure.map_congr ha]
  exact ((MoT.S03F1.isGauss_iff_gau.1
    (MoT.S03F1.isGauss_id.2 lateral_gaussian)).law (MoT.S03J1.ker_latC ⊤) trivial).2

/-- Density promotes Gaussian test pairings to all continuous Hilbert functionals. -/
theorem roundLateral_gaussian : IsGaussian roundLateralLaw := by
  apply isGaussian_of_map_eq_gaussianReal
  intro L
  obtain ⟨v, hv⟩ := dual_is_evaluation L
  obtain ⟨φ, hφ⟩ := hOneTest_dense v
  obtain ⟨m, w, hw, -⟩ := Lib.N29_7.Mean.gaussian_limit
    (ν := roundLateralLaw)
    (X := fun n H => H (hOneTest (φ n))) (Y := fun H => L H)
    (fun n => (ContinuousLinearMap.apply ℝ ℝ (hOneTest (φ n))).continuous.measurable)
    L.continuous.measurable
    (fun H => by simpa only [hv, Function.comp_def] using (H.continuous.tendsto v).comp hφ)
    (fun _ => 0)
    (fun n => (MoT.S03F1.pair MoT.latC (P11.groundTest (φ n))
      (P11.groundTest (φ n))).toNNReal)
    (fun n => roundLateral_test_law (φ n))
  exact ⟨m, w, hw⟩

/-- Fernique's theorem gives the finite second norm moment. -/
theorem lateral_second_moment :
    Integrable (fun h : PlaneField => ‖scalarize 0 h‖ ^ 2) lateralLaw := by
  let := roundLateral_gaussian
  have h := IsGaussian.memLp_two_id (μ := roundLateralLaw)
  have hi : Integrable (fun H : HMinusOne => ‖H‖ ^ 2) roundLateralLaw :=
    (memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).1 h
  exact (integrable_map_measure ((continuous_norm (E := HMinusOne)).pow 2).aestronglyMeasurable
    (P11.measurable_scalarize 0).aemeasurable).1 hi

/-- U2.1-Lateral, with no skeleton assumptions. -/
theorem U2_1_Lateral_of : CriticalFK.S01.U2_1_Lateral := by
  exact ⟨lateral_gaussian, fun a ha => (MoT.S03F3.symm_plane.1 a ha).2,
    P11.measurable_scalarize 0, lateral_represents, lateral_second_moment,
    lateral_radial_zero⟩

end CriticalFK.P43
