import CriticalFK.P48TestTransport

noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open scoped Classical
namespace CriticalFK.P48
open ST2 S01 P10

theorem weighted_composition_bound_explicit (f : Sphere ≃ₜ Sphere)
    (hf : SmoothPositiveDiffeomorphism f) (a : Sphere → ℝ) (ha : SmoothSphereFunction a)
    {A B C L : ℝ} (hA0 : 0 ≤ A) (hB0 : 0 ≤ B) (hC0 : 0 ≤ C) (hL0 : 0 ≤ L)
    (hA : ∀ x, |a x| ≤ A)
    (hB : ∀ z, ‖fderiv ℝ (fun w => a (pt w)) z‖ ^ 2 ≤ B * ground z)
    (hC : ∀ z, f (pt z) ≠ pole →
      ground (chartRead f false false z) * ‖fderiv ℝ (chartRead f false false) z‖ ^ 2 ≤ C * ground z)
    (hLJ : ∀ x, 1 ≤ L * roundJacobian f x) :
    ∀ g : Sphere → ℝ, SmoothSphereFunction g →
      ‖sphereHOne (fun x => g (f x) * a x)‖ ≤
        Real.sqrt ((A ^ 2 + 2 * B + 2 * A ^ 2 * C) * L) * ‖sphereHOne g‖ := by
  let D := A ^ 2 + 2 * B + 2 * A ^ 2 * C
  have hD : 0 ≤ D := by dsimp [D]; positivity
  intro g hg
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
      hA hB hC hg hz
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

theorem testTransport_norm_bound (f : Sphere ≃ₜ Sphere) (hf : SmoothPositiveDiffeomorphism f)
    {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ g : Sphere → ℝ, SmoothSphereFunction g →
      ‖sphereHOne (fun x => g (f.symm x) * roundJacobian f.symm x)‖ ≤ C * ‖sphereHOne g‖) :
    ‖testTransport f‖ ≤ C := by
  apply ContinuousLinearMap.opNorm_le_bound _ hC0
  intro u
  have hc : IsClosed {v : HOne | ‖testTransport f v‖ ≤ C * ‖v‖} :=
    isClosed_le (testTransport f).continuous.norm (continuous_const.mul continuous_norm)
  apply closure_minimal (s := range smoothHOneLinear) _ hc (smoothHOneLinear_dense u)
  rintro _ ⟨g, rfl⟩
  change ‖testTransport f (sphereHOne g)‖ ≤ _
  rw [testTransport_spec f hf g g.property]
  exact hC g g.property

end CriticalFK.P48
