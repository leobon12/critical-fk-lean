import CriticalFK.P38BoundaryChart
import CriticalFK.P205Chart

/-! P1224: a conformal map of the half-plane onto the disc, turned by one angle, is
`z ↦ -(z - ζ) / (z - conj ζ)`. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology Metric
open IGBlueprint hiding cayley
open SupercriticalConformalCovariance
namespace CriticalFK.P1224
open QuantumZipper.CA

theorem normal_form {m : ℂ → ℂ} (hd : DifferentiableOn ℂ m (points hWin))
    (hb : BijOn m (points hWin) (ball 0 1)) :
    ∃ (θ : ℝ) (ζ : ℂ), 0 < ζ.im ∧
      ∀ z ∈ points hWin, cis (-θ) * m z = -(z - ζ) / (z - star ζ) := by
  obtain ⟨ζ, hζ, h0⟩ := hb.surjOn (mem_ball_self (x := (0 : ℂ)) one_pos)
  have hi : 0 < ζ.im := hζ
  let A : ℂ → ℂ := fun z => (ζ.im : ℂ) * z + (ζ.re : ℂ)
  have hA : BijOn A (points hWin) (points hWin) := bijOn_affine_H hi
  have hAd : Differentiable ℂ A := by fun_prop
  have hne : ∀ {w : ℂ}, w ∈ ball (0 : ℂ) 1 → w ≠ 1 := fun {w} hw h => by
    rw [h, mem_ball_zero_iff, norm_one] at hw; exact lt_irrefl _ hw
  have hinv : InvOn cayley cayleyInv (ball (0 : ℂ) 1) (points hWin) :=
    ⟨fun w hw => cayley_cayleyInv (hne hw),
      fun z hz => cayleyInv_cayley (Lib.HydroBdry.mem_H_ne hz)⟩
  have hC : BijOn cayleyInv (ball 0 1) (points hWin) :=
    hinv.bijOn (fun w hw => cayleyInv_mem_H hw) fun z hz => cayley_mem_ball hz
  have hCd : DifferentiableOn ℂ cayleyInv (ball 0 1) := fun w hw =>
    (differentiableAt_cayleyInv (hne hw)).differentiableWithinAt
  have hF : DifferentiableOn ℂ (m ∘ A ∘ cayleyInv) (ball 0 1) :=
    hd.comp (hAd.comp_differentiableOn hCd) (hA.mapsTo.comp hC.mapsTo)
  have hF0 : (m ∘ A ∘ cayleyInv) 0 = 0 := by
    have : A (cayleyInv 0) = ζ := by
      apply Complex.ext <;> simp [A, cayleyInv]
    simp only [Function.comp_apply, this, h0]
  obtain ⟨u, hu, he⟩ := exists_rotation_of_bijOn_ball hF (hb.comp (hA.comp hC)) hF0
  have hcis : cis (Complex.arg (-u)) = -u := by
    have := Complex.norm_mul_exp_arg_mul_I (-u)
    rw [norm_neg, hu] at this
    simpa [cis] using this
  refine ⟨Complex.arg (-u), ζ, hi, fun z hz => ?_⟩
  have hz' : 0 < z.im := hz
  obtain ⟨s, hs, rfl⟩ := hA.surjOn hz
  have h1 := he (cayley_mem_ball hs)
  simp only [Function.comp_apply, cayleyInv_cayley (Lib.HydroBdry.mem_H_ne hs)] at h1
  have h2 : cis (-Complex.arg (-u)) * -u = 1 := by
    have := P205.cis_neg_mul (Complex.arg (-u)) 1
    rwa [mul_one, hcis] at this
  have h3 : A s - ζ = ζ.im * (s - Complex.I) := by
    apply Complex.ext <;> (simp [A]; try ring)
  have h4 : A s - star ζ = ζ.im * (s + Complex.I) := by
    apply Complex.ext <;> (simp [A]; try ring)
  have h5 : (ζ.im : ℂ) ≠ 0 := by exact_mod_cast hi.ne'
  have h6 : -(A s - ζ) / (A s - star ζ) = -cayley s := by
    rw [h3, h4, neg_div, mul_div_mul_left _ _ h5]; rfl
  rw [h6, h1]
  linear_combination -(cayley s) * h2

end CriticalFK.P1224
