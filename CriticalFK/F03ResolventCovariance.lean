import CriticalFK.F03ResolventAverage
import CriticalFK.F03MeanSlopes

noncomputable section
open Real MeasureTheory Filter Set
open scoped Topology

namespace CriticalFK.F03

lemma angleAverage_cutParam {A B : ℝ} (hA : 0 ≤ A) (hAB : A ≤ B) :
    angleAverage (cutParam A B) = (A + B) / 2 := by
  rw [← moment_two hA hAB]
  apply angleAverage_congr
  intro θ _
  simpa only [moment, zpow_ofNat, cutParam] using (arcSqrt_sq hA hAB θ).symm

lemma angleAverage_affine_resolvent_second {A B a b : ℝ}
    (hA : 0 ≤ A) (hAB : A ≤ B)
    (hpA : 0 < a + b * A) (hpB : 0 < a + b * B) (hb : b ≠ 0) :
    angleAverage (fun θ => cutParam A B θ ^ 2 / (a + b * cutParam A B θ)) =
      (A + B) / (2 * b) - a / b *
        ((1 - a / sqrt ((a + b * A) * (a + b * B))) / b) := by
  have hp (θ : ℝ) : 0 < a + b * cutParam A B θ := by
    rw [affine_cutParam]
    exact cutParam_pos hpA hpB θ
  have hf : Continuous (fun θ => cutParam A B θ / (a + b * cutParam A B θ)) :=
    (cutParam_continuous A B).div (by unfold cutParam; fun_prop) (fun θ => (hp θ).ne')
  have he (θ : ℝ) : cutParam A B θ ^ 2 / (a + b * cutParam A B θ) =
      (1 / b) * cutParam A B θ + (-a / b) * (cutParam A B θ / (a + b * cutParam A B θ)) := by
    have hn : a + cutParam A B θ * b ≠ 0 := by nlinarith [hp θ]
    field_simp [hb, hn, (hp θ).ne']
    ring
  simp_rw [he]
  rw [angleAverage_linear (cutParam_continuous A B) hf,
    angleAverage_cutParam hA hAB, angleAverage_affine_resolvent_first hpA hpB hb]
  ring

/-- A semicircle resolvent equals the covariance of the corresponding square-root resolvent. -/
lemma resolvent_covariance {A B a b : ℝ} (hA : 0 ≤ A) (hAB : A ≤ B)
    (hpA : 0 < a + b * A) (hpB : 0 < a + b * B) (hb : b ≠ 0) :
    angleAverage (fun θ => a * cutPolynomial A B (cutParam A B θ) /
      (sqrt ((a + b * A) * (a + b * B)) * (a + b * cutParam A B θ))) =
    angleAverage (fun θ => (cutParam A B θ - (A + B) / 2) * cutParam A B θ /
      (a + b * cutParam A B θ)) := by
  let G := sqrt ((a + b * A) * (a + b * B))
  have hG : 0 < G := sqrt_pos.mpr (mul_pos hpA hpB)
  have hsq : G ^ 2 = (a + b * A) * (a + b * B) := sq_sqrt (mul_pos hpA hpB).le
  have hp (θ : ℝ) : 0 < a + b * cutParam A B θ := by
    rw [affine_cutParam]
    exact cutParam_pos hpA hpB θ
  have hden : Continuous (fun θ => a + b * cutParam A B θ) := by unfold cutParam; fun_prop
  have h0 : Continuous (fun θ => 1 / (a + b * cutParam A B θ)) :=
    continuous_const.div hden (fun θ => (hp θ).ne')
  have h1 : Continuous (fun θ => cutParam A B θ / (a + b * cutParam A B θ)) :=
    (cutParam_continuous A B).div hden (fun θ => (hp θ).ne')
  have h2 : Continuous (fun θ => cutParam A B θ ^ 2 / (a + b * cutParam A B θ)) :=
    ((cutParam_continuous A B).pow 2).div hden (fun θ => (hp θ).ne')
  have h01 : Continuous (fun θ => (-A * B) * (1 / (a + b * cutParam A B θ)) +
      (A + B) * (cutParam A B θ / (a + b * cutParam A B θ))) := by
    exact (h0.const_mul _).add (h1.const_mul _)
  have heL (θ : ℝ) : a * cutPolynomial A B (cutParam A B θ) /
      (G * (a + b * cutParam A B θ)) = (a / G) *
      ((-A * B) * (1 / (a + b * cutParam A B θ)) +
        (A + B) * (cutParam A B θ / (a + b * cutParam A B θ)) -
          cutParam A B θ ^ 2 / (a + b * cutParam A B θ)) := by
    unfold cutPolynomial
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  have heR (θ : ℝ) : (cutParam A B θ - (A + B) / 2) * cutParam A B θ /
      (a + b * cutParam A B θ) = cutParam A B θ ^ 2 / (a + b * cutParam A B θ) -
        ((A + B) / 2) * (cutParam A B θ / (a + b * cutParam A B θ)) := by ring
  change angleAverage (fun θ => a * cutPolynomial A B (cutParam A B θ) /
      (G * (a + b * cutParam A B θ))) = _
  simp_rw [heL, heR]
  rw [angleAverage_mul, angleAverage_sub h01 h2,
    angleAverage_linear h0 h1, angleAverage_sub h2 (h1.const_mul _), angleAverage_mul,
    angleAverage_affine_resolvent hpA hpB,
    angleAverage_affine_resolvent_first hpA hpB hb,
    angleAverage_affine_resolvent_second hA hAB hpA hpB hb]
  change a / G * (-A * B * (1 / G) + (A + B) * ((1 - a / G) / b) -
    ((A + B) / (2 * b) - a / b * ((1 - a / G) / b))) =
    (A + B) / (2 * b) - a / b * ((1 - a / G) / b) - (A + B) / 2 * ((1 - a / G) / b)
  field_simp
  linear_combination 2 * a * hsq

end CriticalFK.F03
