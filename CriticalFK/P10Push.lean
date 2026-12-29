import CriticalFK.P10MobiusChart
import CriticalFK.P10Extension

noncomputable section
open MeasureTheory Set Topology IGBlueprint
open scoped Classical
namespace CriticalFK.P10
open ST2 Lib.N2_3R Lib.N4_6FieldCompose

@[simp] theorem incl_apply {U V : Window} (h : V ≤ U) (φ : Test V) (z : ℂ) :
    incl V U φ z = φ z := by simp [incl, TestFunction.monoCLM_apply, h]

theorem push_ext {V : Window} {f : ℂ → ℂ}
    (hd : DifferentiableOn ℂ f (points V)) (hi : InjOn f (points V))
    {φ ψ : PlaneTest} (hφ : tsupport φ ⊆ f '' points V) (hψ : tsupport ψ ⊆ f '' points V)
    (he : ∀ z ∈ points V, φ (f z) * ‖deriv f z‖ ^ 2 = ψ (f z) * ‖deriv f z‖ ^ 2) : φ = ψ := by
  ext y
  by_cases hy : y ∈ f '' points V
  · obtain ⟨z, hz, rfl⟩ := hy
    exact mul_right_cancel₀ (pow_ne_zero _ (norm_ne_zero_iff.mpr
      (QuantumZipper.CA.deriv_ne_zero_of_injOn V.isOpen hd hi hz))) (he z hz)
  · rw [image_eq_zero_of_notMem_tsupport (fun h => hy (hφ h)),
      image_eq_zero_of_notMem_tsupport (fun h => hy (hψ h))]

theorem exists_push {V : Window} {f : ℂ → ℂ}
    (hd : DifferentiableOn ℂ f (points V)) (hi : InjOn f (points V)) :
    ∃ P : Test V →ₗ[ℝ] PlaneTest,
      (∀ φ, tsupport (P φ : ℂ → ℝ) ⊆ f '' points V) ∧
      (∀ (a : ℂ → ℝ) (φ : Test V), ∫ y, a y * P φ y = ∫ z, a (f z) * φ z) ∧
      ∀ (φ : Test V), ∀ z ∈ points V, P φ (f z) * ‖deriv f z‖ ^ 2 = φ z := by
  obtain ⟨P, hPs, -, hPi, hPj⟩ := pullAdd_rule (U := ⊤) hd hi (fun _ _ => trivial)
    (b := fun _ => 0) continuousOn_const
  refine ⟨{ toFun := P, map_add' := ?_, map_smul' := ?_ }, hPs, hPi, hPj⟩
  · intro φ ψ
    apply push_ext hd hi (hPs _) ((tsupport_add _ _).trans (union_subset (hPs _) (hPs _)))
    intro z hz
    change P (φ + ψ) (f z) * _ = (P φ (f z) + P ψ (f z)) * _
    rw [add_mul, hPj _ z hz, hPj _ z hz, hPj _ z hz]
    rfl
  · intro t φ
    have hs : tsupport (t • P φ : PlaneTest) ⊆ f '' points V := by
      change tsupport (fun z => t * P φ z) ⊆ _
      exact (tsupport_mul_subset_right (f := fun _ => t) (g := (P φ : ℂ → ℝ))).trans (hPs φ)
    apply push_ext hd hi (hPs _) hs
    intro z hz
    change P (t • φ) (f z) * _ = (t * P φ (f z)) * _
    rw [mul_assoc, hPj _ z hz, hPj _ z hz]
    rfl

theorem mobius_scalar_extension (H : HMinusOne) (a b c d : ℂ) (hdet : a * d - b * c ≠ 0)
    (P : Test (mobiusWindow c d) →ₗ[ℝ] PlaneTest)
    (hPs : ∀ φ, tsupport (P φ : ℂ → ℝ) ⊆ mobiusLocal a b c d '' points (mobiusWindow c d))
    (hPi : ∀ (t : ℂ → ℝ) (φ : Test (mobiusWindow c d)),
      ∫ y, t y * P φ y = ∫ z, t (mobiusLocal a b c d z) * φ z)
    (hPj : ∀ (φ : Test (mobiusWindow c d)), ∀ z ∈ points (mobiusWindow c d),
      P φ (mobiusLocal a b c d z) * ‖deriv (mobiusLocal a b c d) z‖ ^ 2 = φ z) :
    ∃ K : HMinusOne, ∀ φ : Test (mobiusWindow c d),
      scalarPlane K (incl (mobiusWindow c d) ⊤ φ) = scalarPlane H (P φ) := by
  let V := mobiusWindow c d
  let f := mobiusLocal a b c d
  let w := roundInverseJacobian a b c d
  have hf := mobiusLocal_conf a b c d hdet
  obtain ⟨m, M, N, hm, hM, hN, hl, hu, hn⟩ := roundInverseJacobian_bounds a b c d hdet
  let C := M + 3 * M ^ 2 + 2 * N
  have hC : 0 ≤ C := by dsimp [C]; positivity
  let A : Test V →ₗ[ℝ] HOne :=
    (hOneTestCLM.comp (dividedTestCLM.comp (incl V ⊤))).toLinearMap
  let B : Test V →ₗ[ℝ] ℝ := (scalarPlane H).toLinearMap.comp P
  have hb (φ : Test V) : ‖B φ‖ ≤ (‖H‖ * Real.sqrt C) * ‖A φ‖ := by
    have he (z : ℂ) (hz : z ∈ points V) :
        dividedTest (P φ) (f z) = dividedTest (incl V ⊤ φ) z * w z := by
      rw [dividedTest_apply, dividedTest_apply, incl_apply le_top]
      have h1 := hPj φ z hz
      have h2 := mobius_round_jacobian a b c d z hdet hz
      change ground (f z) * ‖deriv f z‖ ^ 2 * w z = ground z at h2
      have hg := ne_of_gt (ground_pos z)
      have hgf := ne_of_gt (ground_pos (f z))
      apply (div_eq_iff hgf).mpr
      field_simp [hg]
      linear_combination -P φ (f z) * h2 + ground (f z) * w z * h1
    have hp := conformal_push_bound hf.1 hf.inj w (roundInverseJacobian_smooth a b c d)
      M N hM hN hu hn (incl V ⊤ φ) (P φ)
      (by simpa only [show (incl V ⊤ φ : ℂ → ℝ) = φ from funext (incl_apply le_top φ), V, points] using φ.tsupport_subset)
      (hPs φ) he (by simpa only [incl_apply le_top] using hPi (dividedTest (P φ)) φ)
    have hp' : ‖hOneTest (dividedTest (P φ))‖ ≤ Real.sqrt C * ‖A φ‖ := by
      apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
      simpa only [mul_pow, Real.sq_sqrt hC, A, ContinuousLinearMap.coe_coe,
        ContinuousLinearMap.comp_apply, hOneTestCLM_apply, dividedTestCLM_apply] using hp
    change ‖scalarPlane H (P φ)‖ ≤ _
    rw [scalarPlane_spec]
    exact (H.le_opNorm _).trans (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hp' (norm_nonneg H))
  obtain ⟨K, hK⟩ := extend_bounded A B (‖H‖ * Real.sqrt C) hb
  refine ⟨K, fun φ => ?_⟩
  rw [scalarPlane_spec]
  simpa only [A, B, LinearMap.comp_apply, ContinuousLinearMap.coe_coe,
    ContinuousLinearMap.comp_apply, hOneTestCLM_apply, dividedTestCLM_apply, V] using! hK φ

end CriticalFK.P10
