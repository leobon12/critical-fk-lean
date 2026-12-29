import CriticalFK.F02ResiduePrimitive
import CriticalFK.F02PrimitiveIntegrals
import CriticalFK.F02ContourGeometry
import CriticalFK.F02LogBranches

/-! Global deformation of Cauchy's coefficient integral to the explicitly
parametrized Hankel contour. The residue is evaluated by a logarithm jump. -/

noncomputable section

open Complex Set
open scoped ComplexConjugate

namespace CriticalFK.F02

theorem coefficient_hankel_deformation {f : ℂ → ℂ} {R θ a ρ ψ : ℝ}
    (hR : 1 < R) (hθ : 0 < θ) (hψ : θ < ψ) (hψ' : ψ < Real.pi / 2)
    (ha : 0 < a) (hρ : 0 < ρ) (hρa : ρ < a) (hρ1 : ρ < 1)
    (houter : ‖1 + (a : ℂ) * exp ((ψ : ℂ) * I)‖ < R)
    (hf : DifferentiableOn ℂ f (deltaDomain R θ)) (n : ℕ) :
    coefficient f n = (2 * Real.pi * I)⁻¹ * hankelContourIntegral f n a ρ ψ := by
  let k : ℂ → ℂ := fun z => f z / z ^ (n + 1)
  let c : ℂ := coefficient f n
  let A : ℂ := 1 + polarPoint a ψ
  let B : ℂ := 1 + polarPoint a (2 * Real.pi - ψ)
  let U : Set ℂ := deltaDomain R θ ∩ slitPlane
  let V : Set ℂ := deltaDomain R θ ∩ {z | -z ∈ slitPlane}
  obtain ⟨F, hF⟩ := exists_primitive_residue_kernel hR hθ (hψ.trans hψ') hf n
  let Fp : ℂ → ℂ := fun z => F z + c * log z
  let Fm : ℂ → ℂ := fun z => F z + c * log (-z)
  have hcU : ContinuousOn k U := continuousOn_coefficient_kernel
    (hf.continuousOn.mono inter_subset_left) (fun z hz => slitPlane_ne_zero hz.2) n
  have hcV : ContinuousOn k V := continuousOn_coefficient_kernel
    (hf.continuousOn.mono inter_subset_left)
    (fun z hz => neg_ne_zero.mp (slitPlane_ne_zero hz.2)) n
  have hdU : ∀ z ∈ U, HasDerivAt Fp (k z) z := by
    intro z hz
    exact residue_primitive_add_log (hF z hz.1 (slitPlane_ne_zero hz.2)) hz.2
  have hdV : ∀ z ∈ V, HasDerivAt Fm (k z) z := by
    intro z hz
    exact residue_primitive_add_log_neg
      (hF z hz.1 (neg_ne_zero.mp (slitPlane_ne_zero hz.2))) hz.2
  have hu := rayIntegral_primitive
    (hankel_ray_mapsTo hθ hψ hψ' ha hρ hρa houter (Or.inl rfl)) hcU hdU
  have hl := rayIntegral_primitive
    (hankel_ray_mapsTo hθ hψ hψ' ha hρ hρa houter (Or.inr rfl)) hcU hdU
  have hi := arcIntegral_primitive
    (hankel_inner_mapsTo hθ hψ hψ' hρ hρa hρ1 houter) hcU hdU
  have ho := arcIntegral_primitive
    (hankel_outer_mapsTo hθ hψ hψ' ha houter) hcV hdV
  have he := outer_arc_endpoints ha (hθ.trans hψ) hψ'
  have hAi : 0 < A.im := (outer_endpoint_re_im ha (hθ.trans hψ) hψ').2
  have hBi : B.im < 0 := by
    dsimp [B]
    rw [polarPoint_two_pi_sub]
    simp only [add_im, one_im, zero_add, conj_im]
    simpa only [A, add_im, one_im, zero_add] using neg_neg_of_pos hAi
  have hcont : hankelContourIntegral f n a ρ ψ = (2 * Real.pi * I) * c := by
    change arcIntegral k 0 (Real.log ‖A‖) (arg A) (2 * Real.pi - arg A) -
      rayIntegral k 1 (Real.log ρ) (Real.log a) (2 * Real.pi - ψ) -
      arcIntegral k 1 (Real.log ρ) ψ (2 * Real.pi - ψ) +
      rayIntegral k 1 (Real.log ρ) (Real.log a) ψ = _
    rw [ho, hl, hi, hu]
    dsimp only [Fm, Fp, A]
    rw [he.1, he.2]
    simp only [zero_add, exp_log_radius ha, exp_log_radius hρ]
    calc
      _ = c * (log (-B) - log (-A) + log A - log B) := by dsimp [A, B]; ring
      _ = _ := by rw [log_branch_jump hAi hBi]; ring
  rw [hcont]
  have hp : (2 * (Real.pi : ℂ) * I) ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
  exact (inv_mul_cancel_left₀ hp c).symm

end CriticalFK.F02
