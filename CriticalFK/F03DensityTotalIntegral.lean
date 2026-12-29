import CriticalFK.F03ResolventCovariance
import CriticalFK.F03RationalHilbert

noncomputable section
open Real MeasureTheory Filter Set
open scoped Topology

namespace CriticalFK.F03

lemma density_total_angle {A B : ℝ} (hA : 0 < A) (hAB : A < B) :
    (∫ t in A..B, inversionDensity A B t) =
      angleAverage (fun θ => angleAverage (fun φ =>
        cutPolynomial A B (cutParam A B θ) * rationalDensityKernel A B (cutParam A B θ) φ)) / 2 := by
  let k := fun t => cutPolynomial A B t / (2 * π) * angleAverage (rationalDensityKernel A B t)
  have he : (∫ t in A..B, inversionDensity A B t) = ∫ t in A..B, k t / cutRoot A B t := by
    apply intervalIntegral.integral_congr_Ioo_of_le hAB.le
    intro t ht
    rw [inversionDensity_rational hA hAB (hA.trans ht.1)]
    have hn := (cutRoot_pos ht).ne'
    have hd : cutRoot A B t ^ 2 = cutPolynomial A B t :=
      sq_sqrt (mul_pos (sub_pos.mpr ht.1) (sub_pos.mpr ht.2)).le
    dsimp [k]
    rw [← hd]
    field_simp
  rw [he, integral_div_cutRoot hAB]
  have hav : (fun θ => angleAverage (fun φ =>
      cutPolynomial A B (cutParam A B θ) * rationalDensityKernel A B (cutParam A B θ) φ)) =
      (fun θ => (2 * π) * k (cutParam A B θ)) := by
    funext θ
    rw [angleAverage_mul]
    dsimp [k]
    field_simp
  rw [hav, angleAverage_mul]
  unfold angleAverage
  field_simp

lemma rational_density_covariance {A B φ : ℝ} (hA : 0 < A) (hAB : A < B)
    (hφ : φ ∈ Ioo 0 (π / 2)) :
    angleAverage (fun θ => cutPolynomial A B (cutParam A B θ) *
      rationalDensityKernel A B (cutParam A B θ) φ) =
    angleAverage (fun θ => (cutParam A B θ - (A + B) / 2) * cutParam A B θ /
      cutParam 1 (cutParam A B θ) φ) := by
  have h := resolvent_covariance (a := cos φ ^ 2) (b := sin φ ^ 2) hA.le hAB.le
    (by simpa only [cutParam, one_mul, mul_comm] using cutParam_pos zero_lt_one hA φ)
    (by simpa only [cutParam, one_mul, mul_comm] using cutParam_pos zero_lt_one (hA.trans hAB) φ)
    (pow_ne_zero _ (sin_cos_pos_of_angle hφ).1.ne')
  convert! h using 1
  · apply angleAverage_congr
    intro θ _
    unfold rationalDensityKernel cutParam
    simp only [one_mul, div_eq_mul_inv, mul_inv_rev]
    rw [mul_comm A (sin φ ^ 2), mul_comm B (sin φ ^ 2)]
    ring
  · apply angleAverage_congr
    intro θ _
    unfold cutParam
    ring

/-- The unweighted integral of the Hilbert-inversion density is an arcsine covariance. -/
theorem inversionDensity_total_integral {A B : ℝ} (hA : 0 < A) (hAB : A < B) :
    (∫ t in A..B, inversionDensity A B t) =
      (moment A B 3 - moment A B 2 * moment A B 1) / 2 := by
  let K := fun θ φ => cutPolynomial A B (cutParam A B θ) *
    rationalDensityKernel A B (cutParam A B θ) φ
  let H := fun θ φ => (cutParam A B θ - (A + B) / 2) * cutParam A B θ /
    cutParam 1 (cutParam A B θ) φ
  have hpos (θ : ℝ) := cutParam_pos hA (hA.trans hAB) θ
  have hK : Continuous (Function.uncurry K) := by
    unfold K rationalDensityKernel cutPolynomial Function.uncurry
    apply Continuous.mul
    · unfold cutParam; fun_prop
    · apply Continuous.div
      · fun_prop
      · unfold cutParam; fun_prop
      · intro p
        exact mul_ne_zero (cutParam_pos zero_lt_one (hpos p.1) p.2).ne'
          (sqrt_pos.mpr (mul_pos (cutParam_pos zero_lt_one hA p.2)
            (cutParam_pos zero_lt_one (hA.trans hAB) p.2))).ne'
  have hH : Continuous (Function.uncurry H) := by
    unfold H Function.uncurry
    apply Continuous.div
    · unfold cutParam; fun_prop
    · unfold cutParam; fun_prop
    · intro p
      exact (cutParam_pos zero_lt_one (hpos p.1) p.2).ne'
  have hswap : angleAverage (fun θ => angleAverage (K θ)) =
      angleAverage (fun θ => angleAverage (H θ)) := by
    rw [angleAverage_swap hK, angleAverage_swap hH]
    apply angleAverage_congr_Ioo
    intro φ hφ
    exact rational_density_covariance hA hAB hφ
  have hinner (θ : ℝ) : angleAverage (H θ) =
      (cutParam A B θ - (A + B) / 2) * arcSqrt A B θ := by
    have he : H θ = (fun φ => (cutParam A B θ - (A + B) / 2) *
        (cutParam A B θ / cutParam 1 (cutParam A B θ) φ)) := by
      funext φ
      dsimp [H]
      ring
    rw [he, angleAverage_mul, angleAverage_sqrt_resolvent (hpos θ)]
    rfl
  rw [density_total_angle hA hAB]
  change angleAverage (fun θ => angleAverage (K θ)) / 2 = _
  rw [hswap]
  simp_rw [hinner]
  congr 1
  have he : (fun θ => (cutParam A B θ - (A + B) / 2) * arcSqrt A B θ) =
      (fun θ => arcSqrt A B θ ^ 3 - ((A + B) / 2) * arcSqrt A B θ) := by
    funext θ
    unfold cutParam
    rw [← arcSqrt_sq hA.le hAB.le θ]
    ring
  have h3 : Continuous (fun θ => arcSqrt A B θ ^ 3) := by
    exact (arcSqrt_continuous A B).pow 3
  rw [he, angleAverage_sub h3
    ((arcSqrt_continuous A B).const_mul _), angleAverage_mul, moment_two hA.le hAB.le]
  simp only [moment, zpow_ofNat, pow_one]

end CriticalFK.F03
