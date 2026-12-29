import CriticalFK.F03PowerAverages
import CriticalFK.F03MomentKernel

noncomputable section
open Real MeasureTheory Filter Set
open scoped Topology

namespace CriticalFK.F03

lemma quadratic_h_symmetrization {A B u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    u ^ 2 * hPolynomial A B u / (u + v) + v ^ 2 * hPolynomial A B v / (v + u) =
      (-u ^ 4 + (A + B) * u ^ 2 - A * B) +
        (u ^ 3 - (A + B) * u) * v + (-u ^ 2 + (A + B)) * v ^ 2 +
          u * v ^ 3 + (-1) * v ^ 4 := by
  have huv : u + v ≠ 0 := (add_pos hu hv).ne'
  have hvu : v + u ≠ 0 := (add_pos hv hu).ne'
  unfold hPolynomial
  field_simp
  ring

/-- The second raw square-root moment is a polynomial in the arcsine moments. -/
theorem diskMoment_zero_two {A B : ℝ} (hA : 0 < A) (hAB : A < B) :
    diskMoment A B 0 2 =
      moment A B 1 * (moment A B 3 - moment A B 2 * moment A B 1) / 4 := by
  let K := fun θ φ => arcSqrt A B θ ^ 2 * hPolynomial A B (arcSqrt A B θ) /
    (arcSqrt A B θ + arcSqrt A B φ)
  have hp := arcSqrt_pos hA hAB.le
  have hu := arcSqrt_continuous A B
  have hK : Continuous (Function.uncurry K) := by
    have he : Function.uncurry K = (fun p : ℝ × ℝ => arcSqrt A B p.1 ^ 2 *
        (hPolynomial A B (arcSqrt A B p.1) / (arcSqrt A B p.1 + arcSqrt A B p.2))) := by
      funext p
      dsimp [K, Function.uncurry]
      ring
    rw [he]
    exact ((hu.comp continuous_fst).pow 2).mul (h_kernel_continuous hA hAB)
  have hs := double_average_symmetrization hK
  have hinner (θ : ℝ) : angleAverage (fun φ => K θ φ + K φ θ) =
      (-arcSqrt A B θ ^ 4 + (A + B) * arcSqrt A B θ ^ 2 - A * B) +
        (arcSqrt A B θ ^ 3 - (A + B) * arcSqrt A B θ) * moment A B 1 +
          (-arcSqrt A B θ ^ 2 + (A + B)) * moment A B 2 +
            arcSqrt A B θ * moment A B 3 + (-1) * moment A B 4 := by
    calc
      _ = angleAverage (fun φ => (-arcSqrt A B θ ^ 4 + (A + B) * arcSqrt A B θ ^ 2 - A * B) +
          (arcSqrt A B θ ^ 3 - (A + B) * arcSqrt A B θ) * arcSqrt A B φ +
            (-arcSqrt A B θ ^ 2 + (A + B)) * arcSqrt A B φ ^ 2 +
              arcSqrt A B θ * arcSqrt A B φ ^ 3 + (-1) * arcSqrt A B φ ^ 4) := by
        apply angleAverage_congr
        intro φ _
        exact quadratic_h_symmetrization (hp θ) (hp φ)
      _ = _ := angleAverage_powers _ _ _ _ _ _ _
  have houter : angleAverage (fun θ => angleAverage (fun φ => K θ φ + K φ θ)) =
      2 * moment A B 1 * (moment A B 3 - moment A B 2 * moment A B 1) := by
    simp_rw [hinner]
    calc
      _ = angleAverage (fun θ => (-A * B + (A + B) * moment A B 2 - moment A B 4) +
          (moment A B 3 - (A + B) * moment A B 1) * arcSqrt A B θ +
            (A + B - moment A B 2) * arcSqrt A B θ ^ 2 +
              moment A B 1 * arcSqrt A B θ ^ 3 + (-1) * arcSqrt A B θ ^ 4) := by
        apply angleAverage_congr
        intros; ring
      _ = _ := by
        rw [angleAverage_powers, moment_four hA hAB, moment_two hA.le hAB.le]
        ring
  have he : diskMoment A B 0 2 = angleAverage (fun θ => angleAverage (K θ)) / 4 := by
    rw [diskMoment_angle hA.le hAB]
    congr 1
    apply angleAverage_congr
    intro θ _
    apply angleAverage_congr
    intro φ _
    dsimp [diskAngleKernel, K, hPolynomial]
    simp only [div_eq_mul_inv, mul_inv_rev]
    field_simp [(hp θ).ne', (add_pos (hp θ) (hp φ)).ne']
    ring
  rw [he]
  linarith

end CriticalFK.F03
