import CriticalFK.P48FamilyJacobian
import CriticalFK.P48GradientBound
import CriticalFK.P48UniformTransport

noncomputable section
open Set Filter Topology IGBlueprint
open scoped Classical OnePoint
namespace CriticalFK.P48
open ST2 S01 P10

theorem SmoothMapFamily.jacobian_bound {A : Type*} [TopologicalSpace A] [CompactSpace A]
    {f : A → Sphere → Sphere} (hf : SmoothMapFamily f) :
    ∃ C ≥ 0, ∀ a x, |roundJacobian (f a) x| ≤ C := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hf.jacobian_continuous.continuousOn
  exact ⟨max C 0, le_max_right _ _, fun a x => (hC (a, x) (mem_univ _)).trans (le_max_left _ _)⟩

theorem SmoothMapFamily.derivative_bound {A : Type*} [TopologicalSpace A] [CompactSpace A]
    {f : A → Sphere → Sphere} (hf : SmoothMapFamily f) :
    ∃ C ≥ 0, ∀ a, ∀ i j : Bool, ∀ z : ℂ, f a (chartPoint i z) ≠ chartPole j →
      ground (chartRead (f a) i j z) * ‖fderiv ℝ (chartRead (f a) i j) z‖ ^ 2 ≤ C * ground z := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hf.stretch_continuous.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun a i j z hz => ?_⟩
  have h := ((le_abs_self (roundStretch (f a) (chartPoint i z))).trans
    (hC (a, chartPoint i z) (mem_univ _))).trans (le_max_left C 0)
  rw [roundStretch_chart (hf.smooth a) i j hz] at h
  unfold chartStretch at h
  apply (div_le_iff₀ (ground_pos z)).mp
  simpa only [div_mul_eq_mul_div] using h

theorem SmoothMapFamily.jacobian_gradient_bound {A : Type*} [TopologicalSpace A] [CompactSpace A]
    {f : A → Sphere → Sphere} (hf : SmoothMapFamily f) :
    ∃ B ≥ 0, ∀ a z, ‖fderiv ℝ (fun w => roundJacobian (f a) (pt w)) z‖ ^ 2 ≤ B * ground z := by
  have hb (i : Bool) : ∃ C : ℝ, ∀ a z, ‖z‖ ≤ 1 →
      ‖fderiv ℝ (fun w => roundJacobian (f a) (chartPoint i w)) z‖ ≤ C := by
    obtain ⟨C, hC⟩ := (isCompact_univ.prod (isCompact_closedBall (0 : ℂ) 1)).exists_bound_of_continuousOn
      (hf.jacobian_chart_fderiv_continuous i).continuousOn
    exact ⟨C, fun a z hz => hC (a, z) ⟨mem_univ _, by simpa using hz⟩⟩
  obtain ⟨C₀, h₀⟩ := hb false
  obtain ⟨C₁, h₁⟩ := hb true
  let C := max 0 (max C₀ C₁)
  have hC : 0 ≤ C := le_max_left _ _
  refine ⟨C ^ 2, sq_nonneg _, fun a z => ?_⟩
  apply sphereFunction_gradient_bound_explicit _ (roundJacobian_smooth (hf.smooth a)) hC _ z
  intro i w hw
  cases i
  · exact (h₀ a w hw).trans ((le_max_left _ _).trans (le_max_right _ _))
  · exact (h₁ a w hw).trans ((le_max_right _ _).trans (le_max_right _ _))

theorem testTransport_family_bound {A : Type*} [TopologicalSpace A] [CompactSpace A]
    (f : A → Sphere ≃ₜ Sphere) (hf : ∀ a, SmoothPositiveDiffeomorphism (f a))
    (hforward : SmoothMapFamily (fun a => f a))
    (hinverse : SmoothMapFamily (fun a => (f a).symm)) :
    ∃ C ≥ 0, ∀ a, ‖testTransport (f a)‖ ≤ C := by
  obtain ⟨M, hM0, hM⟩ := hinverse.jacobian_bound
  obtain ⟨B, hB0, hB⟩ := hinverse.jacobian_gradient_bound
  obtain ⟨D, hD0, hD⟩ := hinverse.derivative_bound
  obtain ⟨L, hL0, hL⟩ := hforward.jacobian_bound
  refine ⟨Real.sqrt ((M ^ 2 + 2 * B + 2 * M ^ 2 * D) * L), Real.sqrt_nonneg _, fun a => ?_⟩
  apply testTransport_norm_bound (f a) (hf a) (Real.sqrt_nonneg _)
  apply weighted_composition_bound_explicit (f a).symm (smoothPositiveDiffeomorphism_symm (f a) (hf a))
    (roundJacobian (f a).symm) (roundJacobian_smooth (hf a).2.1)
    hM0 hB0 hD0 hL0 (hM a) (hB a) (hD a false false)
  intro x
  have hJ := roundJacobian_inverse (f a).symm (hf a).2.1 (hf a).1 x
  have h := (le_abs_self (roundJacobian (f a) ((f a).symm x))).trans (hL a ((f a).symm x))
  calc
    1 = roundJacobian (f a) ((f a).symm x) * roundJacobian (f a).symm x := hJ.symm
    _ ≤ L * roundJacobian (f a).symm x := mul_le_mul_of_nonneg_right h
      ((smoothPositiveDiffeomorphism_symm (f a) (hf a)).2.2 x).le

end CriticalFK.P48
