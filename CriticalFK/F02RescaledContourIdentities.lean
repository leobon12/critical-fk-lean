import CriticalFK.F02RayScaling
import CriticalFK.F02RescaledValues

/-! Exact normalization identities, retaining all Jacobian factors. -/

noncomputable section

open Complex Set
open scoped Interval

namespace CriticalFK.F02

theorem normalized_ray_integrand (f : ℂ → ℂ) (α β : ℝ) (n : ℕ) (ψ t : ℝ) :
    (exp ((ψ : ℂ) * I) *
      (f (1 + polarPoint (t / n) ψ) / (1 + polarPoint (t / n) ψ) ^ (n + 1))) /
      (singularityScale α β n : ℂ) =
        rescaledRayIntegrand f α β n (exp ((ψ : ℂ) * I)) t := by
  simp only [rescaledRayIntegrand, rescaledValue, polarPoint, ofReal_div, ofReal_natCast]
  rw [show (t : ℂ) * exp ((ψ : ℂ) * I) / n =
    (t : ℂ) / n * exp ((ψ : ℂ) * I) by ring]
  ring

theorem rayIntegral_normalized {f : ℂ → ℂ} {α β a ψ : ℝ} {n : ℕ}
    (hn : 1 < n) (ha : 0 < a)
    (hf : ContinuousOn (fun r : ℝ => f (1 + polarPoint r ψ) /
      (1 + polarPoint r ψ) ^ (n + 1)) (uIcc (1 / n) a)) :
    rayIntegral (fun z => f z / z ^ (n + 1)) 1 (Real.log (1 / n)) (Real.log a) ψ /
      (coefficientScale α β n : ℂ) =
      ∫ t : ℝ in 1..(n : ℝ) * a, rescaledRayIntegrand f α β n (exp ((ψ : ℂ) * I)) t := by
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hn)
  have hnc : (n : ℂ) ≠ 0 := by exact_mod_cast (Nat.ne_zero_of_lt hn)
  have hs : (singularityScale α β n : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (singularityScale_pos α β (by exact_mod_cast hn)).ne'
  rw [rayIntegral_eq_radius_integral (one_div_pos.mpr hn0) ha hf,
    radius_integral_rescale _ hn0.ne', mul_one_div_cancel hn0.ne',
    coefficientScale_eq_singularityScale_div α β (Nat.zero_lt_of_lt hn), ofReal_div, ofReal_natCast]
  have halg (J : ℂ) : (n : ℂ)⁻¹ * J / ((singularityScale α β n : ℂ) / n) =
      J / (singularityScale α β n : ℂ) := by field_simp
  rw [halg, ← intervalIntegral.integral_div]
  apply intervalIntegral.integral_congr
  intro t ht
  exact normalized_ray_integrand f α β n ψ t

theorem inner_arc_normalized (f : ℂ → ℂ) (α β : ℝ) {n : ℕ} (hn : 1 < n) (u v : ℝ) :
    arcIntegral (fun z => f z / z ^ (n + 1)) 1 (Real.log (1 / n)) u v /
      (coefficientScale α β n : ℂ) =
      I * ∫ t : ℝ in u..v, rescaledInnerIntegrand f α β n (exp ((t : ℂ) * I)) := by
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hn)
  have hnc : (n : ℂ) ≠ 0 := by exact_mod_cast (Nat.ne_zero_of_lt hn)
  have hs : (singularityScale α β n : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (singularityScale_pos α β (by exact_mod_cast hn)).ne'
  rw [arcIntegral, mul_div_assoc, ← intervalIntegral.integral_div]
  congr 1
  apply intervalIntegral.integral_congr
  intro t ht
  dsimp only
  rw [exp_log_radius (one_div_pos.mpr hn0), polarPoint,
    coefficientScale_eq_singularityScale_div α β (Nat.zero_lt_of_lt hn)]
  simp only [ofReal_div, ofReal_one, ofReal_inv, ofReal_natCast, one_div,
    rescaledInnerIntegrand, rescaledValue]
  rw [show (n : ℂ)⁻¹ * exp ((t : ℂ) * I) = exp ((t : ℂ) * I) / n by ring]
  field_simp

end CriticalFK.F02
