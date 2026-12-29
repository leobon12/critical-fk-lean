import CriticalFK.P48TransportEstimate

noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open scoped Classical
namespace CriticalFK.P48
open ST2 S01 P10

theorem smooth_weighted_composition_bound (f : Sphere ≃ₜ Sphere)
    (hf : SmoothPositiveDiffeomorphism f) (a : Sphere → ℝ) (ha : SmoothSphereFunction a) :
    ∃ C ≥ 0, ∀ g : Sphere → ℝ, SmoothSphereFunction g →
      ‖sphereHOne (fun x => g (f x) * a x)‖ ≤ C * ‖sphereHOne g‖ := by
  obtain ⟨A, hA⟩ := isCompact_univ.exists_bound_of_continuousOn ha.1.continuousOn
  have hA0 : 0 ≤ A := (norm_nonneg (a pole)).trans (hA pole (mem_univ _))
  obtain ⟨B, hB0, hB⟩ := sphereFunction_gradient_bound a ha
  obtain ⟨C, hC0, hC⟩ := smoothMap_derivative_bound hf.1
  obtain ⟨L, hL⟩ := isCompact_univ.exists_bound_of_continuousOn
    (roundJacobian_smooth hf.2.1).1.continuousOn
  have hL0 : 0 ≤ L := (norm_nonneg (roundJacobian f.symm pole)).trans (hL pole (mem_univ _))
  have hLJ (x : Sphere) : 1 ≤ L * roundJacobian f x := by
    have hj := roundJacobian_inverse f hf.1 hf.2.1 x
    calc
      1 = roundJacobian f.symm (f x) * roundJacobian f x := hj.symm
      _ ≤ L * roundJacobian f x := mul_le_mul_of_nonneg_right
        ((le_abs_self _).trans (hL (f x) (mem_univ _))) (hf.2.2 x).le
  let D := A ^ 2 + 2 * B + 2 * A ^ 2 * C
  have hD : 0 ≤ D := by dsimp [D]; positivity
  refine ⟨Real.sqrt (D * L), Real.sqrt_nonneg _, fun g hg => ?_⟩
  let r : ℂ → ℝ := fun w => ‖sphereFunctionJet g w‖ ^ 2 / ground w
  have hr0 (w : ℂ) : 0 ≤ r w := div_nonneg (sq_nonneg _) (ground_pos w).le
  have hr : (fun z => ground z * r z) = fun z => ‖sphereFunctionJet g z‖ ^ 2 := by
    funext z
    dsimp [r]
    field_simp [ne_of_gt (ground_pos z)]
  have hri : Integrable (fun z => ground z * r z) := by
    rw [hr]
    exact sphereFunctionJet_sq_integrable g hg
  have hpi := (round_change_variables_integrable f hf false false r).mp hri
  have hgp : SmoothSphereFunction (fun x => g (f x) * a x) :=
    smoothSphereFunction_mul (smoothSphereFunction_comp hg hf.1) ha
  have hp : ∀ᵐ z : ℂ ∂volume,
      ‖sphereFunctionJet (fun x => g (f x) * a x) z‖ ^ 2 ≤
        (D * L) * (ground z * roundJacobian f (pt z) * r (chartRead f false false z)) := by
    filter_upwards [chartDomain_ae f false false] with z hz
    have h := weighted_composition_jet_bound hf.1 ha hA0 hB0 hC0
      (fun x => hA x (mem_univ _)) hB (hC false false) hg hz
    change _ ≤ D * ground z * r (chartRead f false false z) at h
    calc
      _ ≤ D * ground z * r (chartRead f false false z) := h
      _ ≤ (D * ground z * r (chartRead f false false z)) * (L * roundJacobian f (pt z)) :=
        le_mul_of_one_le_right (mul_nonneg (mul_nonneg hD (ground_pos z).le) (hr0 _)) (hLJ _)
      _ = _ := by ring
  have hnorm : ‖sphereHOne (fun x => g (f x) * a x)‖ ^ 2 ≤
      D * L * ‖sphereHOne g‖ ^ 2 := by
    rw [sphereHOne_norm_sq _ hgp, sphereHOne_norm_sq _ hg]
    calc
      _ ≤ ∫ z, (D * L) * (ground z * roundJacobian f (pt z) * r (chartRead f false false z)) :=
        integral_mono_ae (sphereFunctionJet_sq_integrable _ hgp) (hpi.const_mul _) hp
      _ = D * L * (∫ z, ground z * r z) := by
        rw [integral_const_mul]
        exact congrArg (fun v : ℝ => D * L * v) (round_change_variables f hf false false r).symm
      _ = _ := by rw [hr]
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
  rw [mul_pow, Real.sq_sqrt (mul_nonneg hD hL0)]
  exact hnorm

theorem exists_testTransport (f : Sphere ≃ₜ Sphere) (hf : SmoothPositiveDiffeomorphism f) :
    ∃ T : HOne →L[ℝ] HOne, TestTransportSpec f T := by
  apply exists_testTransport_of_bound f hf
  obtain ⟨C, _, hC⟩ := smooth_weighted_composition_bound f.symm
    (smoothPositiveDiffeomorphism_symm f hf) (roundJacobian f.symm) (roundJacobian_smooth hf.2.1)
  exact ⟨C, hC⟩

theorem testTransport_spec (f : Sphere ≃ₜ Sphere) (hf : SmoothPositiveDiffeomorphism f) :
    TestTransportSpec f (testTransport f) :=
  Classical.epsilon_spec (exists_testTransport f hf)

end CriticalFK.P48
