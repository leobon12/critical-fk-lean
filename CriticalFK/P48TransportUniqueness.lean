import CriticalFK.P48SmoothApprox

noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open scoped Classical
namespace CriticalFK.P48
open ST2 S01 P10

def sphereTest (φ : PlaneTest) (x : Sphere) : ℝ := x.elim 0 φ

@[simp] theorem sphereTest_pt (φ : PlaneTest) (z : ℂ) : sphereTest φ (pt z) = φ z := rfl

theorem sphereTest_zero_near_pole (φ : PlaneTest) : sphereTest φ =ᶠ[𝓝 pole] fun _ => 0 := by
  have hK := φ.hasCompactSupport.image OnePoint.continuous_coe
  have h0 : pole ∉ pt '' tsupport φ := by simp [pt, pole]
  filter_upwards [hK.isClosed.isOpen_compl.mem_nhds h0] with x hx
  induction x using OnePoint.rec with
  | infty => rfl
  | coe z =>
    change φ z = 0
    exact image_eq_zero_of_notMem_tsupport (fun h => hx ⟨z, h, rfl⟩)

theorem sphereTest_continuous (φ : PlaneTest) : Continuous (sphereTest φ) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  induction x using OnePoint.rec with
  | infty =>
    exact continuousAt_const.congr_of_eventuallyEq (sphereTest_zero_near_pole φ)
  | coe z =>
    exact OnePoint.continuousAt_coe.mpr φ.continuous.continuousAt

theorem inversion_continuous : Continuous inversion := by
  obtain ⟨f, hf⟩ := exists_frac 0 1 1 0 (by norm_num)
  exact f.continuous.congr hf

theorem sphereTest_smooth (φ : PlaneTest) : SmoothSphereFunction (sphereTest φ) := by
  refine ⟨sphereTest_continuous φ, ?_⟩
  intro i
  cases i
  · exact φ.contDiff
  · apply contDiff_iff_contDiffAt.mpr
    intro z
    by_cases hz : z = 0
    · subst z
      have hp : Continuous (chartPoint true) := inversion_continuous.comp OnePoint.continuous_coe
      have he : (fun w => sphereTest φ (chartPoint true w)) =ᶠ[𝓝 0] fun _ => 0 := by
        have hlim : Tendsto (chartPoint true) (𝓝 0) (𝓝 pole) := by
          convert hp.continuousAt.tendsto using 1
          simp [chartPoint, inversion, fractional, pt]
        exact (sphereTest_zero_near_pole φ).comp_tendsto hlim
      exact contDiffAt_const.congr_of_eventuallyEq he
    · have he : (fun w => sphereTest φ (chartPoint true w)) =ᶠ[𝓝 z] fun w => φ w⁻¹ := by
        filter_upwards [isOpen_compl_singleton.mem_nhds hz] with w hw
        change w ≠ 0 at hw
        simp [sphereTest, chartPoint, inversion, fractional, pt, hw]
      exact (φ.contDiff.contDiffAt.comp z (contDiffAt_inv ℝ hz)).congr_of_eventuallyEq he

theorem sphereHOne_sphereTest (φ : PlaneTest) : sphereHOne (sphereTest φ) = hOneTest φ := by
  apply Subtype.ext
  have he : sphereFunctionJet (sphereTest φ) = roundJet φ := rfl
  have hL : sphereFunctionJetLp (sphereTest φ) = jetLp φ := by
    simp only [sphereFunctionJetLp, he, jetLp]
  rw [sphereHOne, dite_eq_left (smoothSphereFunction_jet_mem_hOne _ (sphereTest_smooth φ))]
  exact hL

theorem hOne_clm_ext {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T S : HOne →L[ℝ] E) (h : ∀ φ : PlaneTest, T (hOneTest φ) = S (hOneTest φ)) : T = S := by
  let : CompleteSpace HOne :=
    (Submodule.isClosed_topologicalClosure (Submodule.span ℝ (range jetLp))).completeSpace_coe
  let π : JetSpace →L[ℝ] HOne := hOneSubmodule.orthogonalProjectionOnto
  have he : EqOn (T.comp π) (S.comp π) (range jetLp) := by
    rintro _ ⟨φ, rfl⟩
    change T (π (hOneTest φ : JetSpace)) = S (π (hOneTest φ : JetSpace))
    simpa [π] using h φ
  ext u
  have hu := ContinuousLinearMap.eqOn_closure_span he u.property
  simpa [π] using hu

theorem testTransportSpec_unique (f : Sphere ≃ₜ Sphere) (T S : HOne →L[ℝ] HOne)
    (hT : TestTransportSpec f T) (hS : TestTransportSpec f S) : T = S := by
  apply hOne_clm_ext
  intro φ
  rw [← sphereHOne_sphereTest]
  exact (hT _ (sphereTest_smooth φ)).trans (hS _ (sphereTest_smooth φ)).symm

end CriticalFK.P48
