import CriticalFK.F10MomentConvolution
import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.Analysis.Calculus.MeanValue

/-! Approximation by odd polynomials, with control of the first derivative. -/
noncomputable section
open Set
open scoped BigOperators
namespace CriticalFK.F10

theorem exists_polynomial_square_approx {a ε : ℝ} (ha : 0 ≤ a) (hε : 0 < ε)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 a)) :
    ∃ p : Polynomial ℝ, ∀ u ∈ Icc (0 : ℝ) a, |p.eval (u ^ 2) - f u| < ε := by
  have hs : MapsTo Real.sqrt (Icc (0 : ℝ) (a ^ 2)) (Icc (0 : ℝ) a) := by
    intro x hx
    exact ⟨Real.sqrt_nonneg _, (Real.sqrt_le_iff.mpr ⟨ha, hx.2⟩)⟩
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn 0 (a ^ 2)
    (fun x => f (Real.sqrt x)) (hf.comp Real.continuous_sqrt.continuousOn hs) ε hε
  refine ⟨p, fun u hu => ?_⟩
  have hsq : u ^ 2 ∈ Icc (0 : ℝ) (a ^ 2) :=
    ⟨sq_nonneg _, pow_le_pow_left₀ hu.1 hu.2 2⟩
  simpa [Real.sqrt_sq hu.1] using hp (u ^ 2) hsq

def oddPrimitive (p : Polynomial ℝ) (u : ℝ) : ℝ :=
  ∑ i ∈ p.support, p.coeff i * u ^ (2 * i + 1) / (2 * i + 1)

theorem oddPrimitive_zero (p : Polynomial ℝ) : oddPrimitive p 0 = 0 := by
  simp [oddPrimitive]

theorem hasDerivAt_oddPrimitive (p : Polynomial ℝ) (u : ℝ) :
    HasDerivAt (oddPrimitive p) (p.eval (u ^ 2)) u := by
  have hd (i : ℕ) : HasDerivAt (fun u : ℝ => p.coeff i * u ^ (2 * i + 1) / (2 * i + 1))
      (p.coeff i * u ^ (2 * i)) u := by
    convert! (((hasDerivAt_id u).pow (2 * i + 1)).const_mul (p.coeff i)).div_const
      (2 * i + 1 : ℝ) using 1 <;> simp
    field_simp
  convert! HasDerivAt.sum (fun i (_ : i ∈ p.support) => hd i) using 1
  · ext x
    simp [oddPrimitive]
  · rw [Polynomial.eval_eq_sum]
    simp [Polynomial.sum, pow_mul]

theorem oddPrimitive_approximation {a ε : ℝ} (ha : 0 ≤ a) (hε : 0 < ε)
    {f f' : ℝ → ℝ} (h0 : f 0 = 0)
    (hf : ∀ u ∈ Icc (0 : ℝ) a, HasDerivAt f (f' u) u)
    (hc : ContinuousOn f' (Icc (0 : ℝ) a)) :
    ∃ p : Polynomial ℝ,
      (∀ u ∈ Icc (0 : ℝ) a, |p.eval (u ^ 2) - f' u| ≤ ε) ∧
      (∀ u ∈ Icc (0 : ℝ) a, |oddPrimitive p u - f u| ≤ ε * u) ∧
      (∀ u ∈ Icc (0 : ℝ) a, ∀ v ∈ Icc (0 : ℝ) a,
        |(oddPrimitive p u - f u) - (oddPrimitive p v - f v)| ≤ ε * |u - v|) := by
  obtain ⟨p, hp⟩ := exists_polynomial_square_approx ha hε hc
  have hd (u : ℝ) (hu : u ∈ Icc (0 : ℝ) a) :
      HasDerivAt (fun u => oddPrimitive p u - f u) (p.eval (u ^ 2) - f' u) u :=
    (hasDerivAt_oddPrimitive p u).sub (hf u hu)
  have hpair (u : ℝ) (hu : u ∈ Icc (0 : ℝ) a) (v : ℝ) (hv : v ∈ Icc (0 : ℝ) a) :
      |(oddPrimitive p u - f u) - (oddPrimitive p v - f v)| ≤ ε * |u - v| := by
    have h := (convex_Icc (0 : ℝ) a).norm_image_sub_le_of_norm_deriv_le
      (fun t ht => (hd t ht).differentiableAt)
      (fun t ht => by rw [(hd t ht).deriv, Real.norm_eq_abs]; exact (hp t ht).le) hv hu
    simpa only [Real.norm_eq_abs] using h
  refine ⟨p, fun u hu => (hp u hu).le, ?_, hpair⟩
  intro u hu
  simpa [oddPrimitive_zero, h0, abs_of_nonneg hu.1] using hpair u hu 0 ⟨le_rfl, ha⟩

end CriticalFK.F10
