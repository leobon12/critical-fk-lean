import CriticalFK.P45Survival
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P45
open S31

lemma midpoint_sqrt {a T : ℝ} (ha : 0 ≤ a) (hT : 2*a+2 ≤ T) :
    0 < (T-a)/2 ∧ Real.sqrt T ≤ 2*Real.sqrt ((T-a)/2) := by
  have hm : 0 < (T-a)/2 := by linarith
  refine ⟨hm, ?_⟩
  have h1 := Real.sq_sqrt (show 0 ≤ T by linarith)
  have h2 := Real.sq_sqrt hm.le
  nlinarith [Real.sqrt_nonneg T, Real.sqrt_nonneg ((T-a)/2)]

lemma midpoint_inverse {a T : ℝ} (ha : 0 ≤ a) (hT : 2*a+2 ≤ T) :
    Real.sqrt T / Real.sqrt ((T-a)/2) ≤ 2 := by
  exact (div_le_iff₀ (Real.sqrt_pos.mpr (midpoint_sqrt ha hT).1)).mpr
    (midpoint_sqrt ha hT).2

lemma midpoint_late_decay {a T R : ℝ} (ha : 0 ≤ a) (hT : 2*a+2 ≤ T) (hR : 0 < R) :
    Real.sqrt T * ((2*barrier T / Real.sqrt ((T-a)/2)) *
      (2*R / Real.sqrt ((T-a)/2))) ≤ 16*R*T^(-(1/8 : ℝ)) := by
  have ht : 0 < T := by linarith
  have hs := Real.sqrt_pos.mpr ht
  have hm := (midpoint_sqrt ha hT).1
  have hm0 := (Real.sqrt_pos.mpr hm).ne'
  have hfactor : Real.sqrt T * ((2*barrier T / Real.sqrt ((T-a)/2)) *
      (2*R / Real.sqrt ((T-a)/2))) = 4*R*barrier T*Real.sqrt T / ((T-a)/2) := by
    calc
      _ = 4*R*barrier T*Real.sqrt T / (Real.sqrt ((T-a)/2))^2 := by ring
      _ = _ := by rw [Real.sq_sqrt hm.le]
  rw [hfactor]
  have hquarter : T/4 ≤ (T-a)/2 := by linarith
  calc
    _ ≤ 4*R*barrier T*Real.sqrt T / (T/4) :=
      div_le_div_of_nonneg_left (by unfold barrier; positivity) (by positivity) hquarter
    _ = 16*R*T^(-(3/8 : ℝ)) := by
      calc
        _ = 16*R*((T^(1/8 : ℝ)*T^(1/2 : ℝ))*T^(-1 : ℝ)) := by
          rw [Real.rpow_neg_one, Real.sqrt_eq_rpow]
          unfold barrier
          ring
        _ = _ := by
          rw [← Real.rpow_add ht, ← Real.rpow_add ht]
          norm_num
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)

end CriticalFK.P45
