import CriticalFK.F05LocalLimit
import MinkowskiContent.Killed.ComplexLaplace

noncomputable section
open MeasureTheory Filter Set
open scoped Topology FourierTransform

namespace CriticalFK.F05

lemma integrable_cauchy_characteristic (s : ℝ) (hs : 0 < s) :
    Integrable (fun u : ℝ => Complex.exp (-(s * |u|) : ℂ)) := by
  simpa only [Complex.ofReal_neg, Complex.ofReal_mul] using
    (MinkowskiContent.Killed.integrable_cexp_neg_mul_abs (a := (s : ℂ)) hs)

theorem inverseFourier_cauchy (s : ℝ) (hs : 0 < s) (x : ℝ) :
    inverseFourier (fun u : ℝ => Complex.exp (-(s * |u|) : ℂ)) x =
      (cauchyDensity s x : ℂ) := by
  have h := MinkowskiContent.Killed.fourier_cexp_neg_mul_abs (a := (s : ℂ)) hs
    (x / (2 * Real.pi))
  rw [Real.fourier_real_eq_integral_exp_smul] at h
  simp only [smul_eq_mul] at h
  have heq : (fun u : ℝ => phase (-u * x) * Complex.exp (-(s * |u|) : ℂ)) =
      (fun u : ℝ => Complex.exp ((-2 * Real.pi * u * (x / (2 * Real.pi)) : ℝ) * Complex.I) *
        Complex.exp (-((s : ℂ) * |u|))) := by
    ext u
    simp only [phase, Complex.ofReal_neg, Complex.ofReal_mul]
    congr 2
    push_cast
    field_simp
  rw [inverseFourier, heq, h]
  unfold cauchyDensity
  push_cast
  have heval : 4 * (Real.pi : ℂ) ^ 2 * ((x : ℂ) / (2 * Real.pi)) ^ 2 = (x : ℂ) ^ 2 := by
    field_simp
    ring
  rw [heval]
  field_simp

lemma cauchyDensity_pos (s x : ℝ) (hs : 0 < s) : 0 < cauchyDensity s x := by
  unfold cauchyDensity
  positivity

lemma continuous_cauchyDensity (s : ℝ) (hs : 0 < s) : Continuous (cauchyDensity s) := by
  apply continuous_const.div (continuous_const.mul (continuous_const.add (continuous_id.pow 2)))
  intro x
  have : 0 < Real.pi * (s ^ 2 + x ^ 2) := by positivity
  exact ne_of_gt this

theorem cauchy_local_limit_of_L1 (p : ℕ → PMF ℤ) (a : ℕ → ℝ)
    (b : ℕ → ℤ) (d : ℤ) (s : ℝ)
    (hd : 0 < d) (hs : 0 < s) (ha : ∀ n, 0 < a n)
    (hp : ∀ n, OnLattice (p n) (b n) d)
    (hL1 : Tendsto (fun n => ∫ u : ℝ,
      ‖truncatedCharacteristic (p n) (a n) d u - Complex.exp (-(s * |u|) : ℂ)‖)
      atTop (𝓝 0)) :
    UniformLocalLimit p a b d (cauchyDensity s) :=
  uniform_local_limit_of_L1 p a b d (cauchyDensity s) _ hd ha hp
    (integrable_cauchy_characteristic s hs) (inverseFourier_cauchy s hs) hL1

#print axioms MinkowskiContent.Killed.fourier_cexp_neg_mul_abs
#print axioms inverseFourier_cauchy

end CriticalFK.F05
