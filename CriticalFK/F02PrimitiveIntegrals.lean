import CriticalFK.F02ContourDefinitions
import Mathlib.Analysis.Complex.RealDeriv

/-! Fundamental theorem of calculus for the parametrized Hankel pieces. -/

noncomputable section

open Complex Set MeasureTheory
open scoped Interval

namespace CriticalFK.F02

theorem integral_path_primitive {γ γ' : ℝ → ℂ} {f F : ℂ → ℂ}
    {U : Set ℂ} {a b : ℝ}
    (hγ : ∀ t ∈ uIcc a b, HasDerivAt γ (γ' t) t)
    (hγ' : ContinuousOn γ' (uIcc a b))
    (hmap : MapsTo γ (uIcc a b) U) (hf : ContinuousOn f U)
    (hF : ∀ z ∈ U, HasDerivAt F (f z) z) :
    (∫ t in a..b, γ' t * f (γ t)) = F (γ b) - F (γ a) := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · intro t ht
    simpa only [Function.comp_def, mul_comm] using
      (hF (γ t) (hmap ht)).comp t (hγ t ht)
  · exact (hγ'.mul (hf.comp (HasDerivAt.continuousOn hγ) hmap)).intervalIntegrable

theorem rayIntegral_primitive {f F : ℂ → ℂ} {U : Set ℂ}
    {center : ℂ} {a b θ : ℝ}
    (hmap : MapsTo (fun x : ℝ => center + exp ((x : ℂ) + θ * I)) (uIcc a b) U)
    (hf : ContinuousOn f U) (hF : ∀ z ∈ U, HasDerivAt F (f z) z) :
    rayIntegral f center a b θ = F (center + exp ((b : ℂ) + θ * I)) -
      F (center + exp ((a : ℂ) + θ * I)) := by
  apply integral_path_primitive (γ' := fun x => exp ((x : ℂ) + θ * I)) _ _ hmap hf hF
  · intro t ht
    simpa using ((((hasDerivAt_id (t : ℂ)).comp_ofReal).add_const
      ((θ : ℂ) * I)).cexp.const_add center)
  · fun_prop

theorem arcIntegral_primitive {f F : ℂ → ℂ} {U : Set ℂ}
    {center : ℂ} {a u v : ℝ}
    (hmap : MapsTo (fun y : ℝ => center + exp ((a : ℂ) + y * I)) (uIcc u v) U)
    (hf : ContinuousOn f U) (hF : ∀ z ∈ U, HasDerivAt F (f z) z) :
    arcIntegral f center a u v = F (center + exp ((a : ℂ) + v * I)) -
      F (center + exp ((a : ℂ) + u * I)) := by
  rw [arcIntegral, ← intervalIntegral.integral_const_mul]
  simp_rw [← mul_assoc]
  apply integral_path_primitive (γ' := fun y => I * exp ((a : ℂ) + y * I))
    _ _ hmap hf hF
  · intro t ht
    simpa only [id_eq, one_mul, mul_one, mul_comm] using
      (((((hasDerivAt_id (t : ℂ)).comp_ofReal).mul_const I).const_add
        (a : ℂ)).cexp.const_add center)
  · fun_prop

end CriticalFK.F02
