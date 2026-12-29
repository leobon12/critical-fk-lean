import CriticalFK.F03MeanSlopes

noncomputable section
open Real MeasureTheory Filter Set
open scoped Topology

namespace CriticalFK.F03

lemma angleAverage_powers (A B a b c d e : ℝ) :
    angleAverage (fun θ => a + b * arcSqrt A B θ + c * arcSqrt A B θ ^ 2 +
      d * arcSqrt A B θ ^ 3 + e * arcSqrt A B θ ^ 4) =
      a + b * moment A B 1 + c * moment A B 2 + d * moment A B 3 + e * moment A B 4 := by
  have hu := arcSqrt_continuous A B
  have hu2 : Continuous (fun θ => arcSqrt A B θ ^ 2) := hu.pow 2
  have hu3 : Continuous (fun θ => arcSqrt A B θ ^ 3) := hu.pow 3
  have hu4 : Continuous (fun θ => arcSqrt A B θ ^ 4) := hu.pow 4
  have h1 : Continuous (fun θ => a + b * arcSqrt A B θ) := by fun_prop
  have h2 : Continuous (fun θ => a + b * arcSqrt A B θ + c * arcSqrt A B θ ^ 2) := by fun_prop
  have h3 : Continuous (fun θ => a + b * arcSqrt A B θ + c * arcSqrt A B θ ^ 2 +
      d * arcSqrt A B θ ^ 3) := by fun_prop
  rw [angleAverage_add h3 (hu4.const_mul e),
    angleAverage_add h2 (hu3.const_mul d),
    angleAverage_add h1 (hu2.const_mul c),
    angleAverage_add continuous_const (hu.const_mul b)]
  simp only [angleAverage_const, angleAverage_mul, moment, zpow_ofNat, pow_one]

lemma moment_four {A B : ℝ} (hA : 0 < A) (hAB : A < B) :
    moment A B 4 = 3 * (A + B) ^ 2 / 8 - A * B / 2 := by
  have hp := arcSqrt_pos hA hAB.le
  have hi := angleAverage_angular_derivative hA hAB
    (G := fun x => x ^ 2) (G' := fun x => 2 * x)
    (by fun_prop) (by fun_prop) (fun x _ => by simpa using hasDerivAt_pow 2 x)
  have he : angleAverage (fun θ => -2 * A * B + 0 * arcSqrt A B θ +
      (3 * (A + B)) * arcSqrt A B θ ^ 2 + 0 * arcSqrt A B θ ^ 3 +
      (-4) * arcSqrt A B θ ^ 4) = 0 := by
    calc
      _ = (B - A) * angleAverage (fun θ =>
          (cos θ ^ 2 - sin θ ^ 2) * arcSqrt A B θ ^ 2 +
            (B - A) * sin θ ^ 2 * cos θ ^ 2 * (2 * arcSqrt A B θ) / arcSqrt A B θ) := by
        rw [← angleAverage_mul]
        apply angleAverage_congr
        intro θ _
        have hs := arcSqrt_sq hA.le hAB.le θ
        have ht := cos_sq_add_sin_sq θ
        have h4 : arcSqrt A B θ ^ 4 = (A * cos θ ^ 2 + B * sin θ ^ 2) ^ 2 := by
          rw [show arcSqrt A B θ ^ 4 = (arcSqrt A B θ ^ 2) ^ 2 by ring, hs]
        field_simp [(hp θ).ne']
        rw [h4, hs, show cos θ ^ 2 = 1 - sin θ ^ 2 by linarith]
        ring
      _ = 0 := by rw [hi, mul_zero]
  rw [angleAverage_powers, moment_two hA.le hAB.le] at he
  nlinarith

lemma angleAverage_parametric_continuous {f : ℝ → ℝ → ℝ}
    (hf : Continuous (Function.uncurry f)) : Continuous (fun θ => angleAverage (f θ)) := by
  unfold angleAverage
  exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hf 0 (π / 2)).const_mul _

lemma double_average_symmetrization {f : ℝ → ℝ → ℝ}
    (hf : Continuous (Function.uncurry f)) :
    2 * angleAverage (fun θ => angleAverage (f θ)) =
      angleAverage (fun θ => angleAverage (fun φ => f θ φ + f φ θ)) := by
  have hswap : Continuous (Function.uncurry (fun θ φ => f φ θ)) := hf.comp continuous_swap
  have he (θ : ℝ) : angleAverage (fun φ => f θ φ + f φ θ) =
      angleAverage (f θ) + angleAverage (fun φ => f φ θ) := by
    apply angleAverage_add
    · exact hf.comp (continuous_const.prodMk continuous_id)
    · exact hf.comp (continuous_id.prodMk continuous_const)
  simp_rw [he]
  rw [angleAverage_add (angleAverage_parametric_continuous hf)
    (angleAverage_parametric_continuous hswap), ← angleAverage_swap hf]
  ring

end CriticalFK.F03
