import CriticalFK.F03ResolventAverage
import CriticalFK.F03PVArcsine

noncomputable section
open Real MeasureTheory Filter Set
open scoped Topology

namespace CriticalFK.F03

lemma angleAverage_congr_Ioo {f g : ℝ → ℝ}
    (h : ∀ θ ∈ Ioo 0 (π / 2), f θ = g θ) : angleAverage f = angleAverage g := by
  unfold angleAverage
  congr 1
  exact intervalIntegral.integral_congr_Ioo_of_le (by positivity) h

lemma rationalDividedKernel_average_twice {A B t : ℝ}
    (hA : 0 < A) (hAB : A < B) (ht : 0 < t) :
    angleAverage (fun θ => angleAverage (rationalDividedKernel A B t (cutParam A B θ))) =
      moment A B 1 - sqrt t := by
  have hB := hA.trans hAB
  let K : ℝ → ℝ → ℝ := fun θ φ => rationalDividedKernel A B t (cutParam A B θ) φ
  let L : ℝ → ℝ → ℝ := fun θ φ => cos φ ^ 2 * (cutParam A B θ - t) /
    (cutParam 1 (cutParam A B θ) φ * cutParam 1 t φ)
  have hK : Continuous (Function.uncurry K) := by
    unfold K rationalDividedKernel Function.uncurry
    apply Continuous.div
    · unfold cutParam; fun_prop
    · unfold cutParam; fun_prop
    · intro p
      exact mul_ne_zero (mul_ne_zero
        (sqrt_pos.mpr (mul_pos (cutParam_pos zero_lt_one hA p.2)
          (cutParam_pos zero_lt_one hB p.2))).ne'
        (cutParam_pos zero_lt_one (cutParam_pos hA hB p.1) p.2).ne')
        (cutParam_pos zero_lt_one ht p.2).ne'
  have hL : Continuous (Function.uncurry L) := by
    unfold L Function.uncurry
    apply Continuous.div
    · unfold cutParam; fun_prop
    · unfold cutParam; fun_prop
    · intro p
      exact mul_ne_zero (cutParam_pos zero_lt_one (cutParam_pos hA hB p.1) p.2).ne'
        (cutParam_pos zero_lt_one ht p.2).ne'
  have hinner (θ : ℝ) : angleAverage (L θ) = arcSqrt A B θ - sqrt t := by
    have he : L θ = (fun φ => (cutParam A B θ - t) *
        (cos φ ^ 2 / (cutParam 1 (cutParam A B θ) φ * cutParam 1 t φ))) := by
      funext φ; dsimp [L]; ring
    rw [he, angleAverage_mul, angleAverage_sqrt_divided_difference (cutParam_pos hA hB θ) ht]
    have hsq : arcSqrt A B θ ^ 2 = cutParam A B θ := arcSqrt_sq hA.le hAB.le θ
    have hsum : arcSqrt A B θ + sqrt t ≠ 0 :=
      ne_of_gt (add_pos (arcSqrt_pos hA hAB.le θ) (sqrt_pos.mpr ht))
    change (cutParam A B θ - t) * (1 / (arcSqrt A B θ + sqrt t)) = _
    field_simp
    nlinarith [hsq, sq_sqrt ht.le]
  change angleAverage (fun θ => angleAverage (K θ)) = _
  calc
    _ = angleAverage (fun φ => angleAverage (fun θ => K θ φ)) := angleAverage_swap hK
    _ = angleAverage (fun φ => angleAverage (fun θ => L θ φ)) := by
      apply angleAverage_congr_Ioo
      intro φ hφ
      exact rationalDividedKernel_average hA hB ht hφ
    _ = angleAverage (fun θ => angleAverage (L θ)) := (angleAverage_swap hL).symm
    _ = angleAverage (fun θ => arcSqrt A B θ - sqrt t) := by simp_rw [hinner]
    _ = _ := by
      rw [angleAverage_sub (arcSqrt_continuous A B) continuous_const, angleAverage_const]
      simp only [moment, zpow_one]

/-- Verification of the proposed density by a nonsingular double integral. -/
theorem inversionDensity_hilbert {A B : ℝ} (hA : 0 < A) (hAB : A < B) :
    HilbertEquation A B (moment A B 1) (inversionDensity A B) := by
  intro t ht
  have hB := hA.trans hAB
  have ht0 := hA.trans ht.1
  let h : ℝ → ℝ := fun x => cutPolynomial A B x / (2 * π) *
    angleAverage (rationalDensityKernel A B x)
  let k : ℝ → ℝ := fun x => angleAverage (rationalDividedKernel A B t x) / (2 * π)
  have hkc : ContinuousOn k (Icc A B) :=
    (rationalDividedKernel_average_continuousOn hA hB ht0).div_const _
  have hf : ∀ x ∈ Icc A B, inversionDensity A B x = arcWeight A B x * h x := by
    intro x hx
    rw [inversionDensity_rational hA hAB (hA.trans_le hx.1)]
    have hsq : cutRoot A B x ^ 2 = cutPolynomial A B x :=
      sq_sqrt (mul_nonneg (sub_nonneg.mpr hx.1) (sub_nonneg.mpr hx.2))
    dsimp [h]
    rw [← hsq]
    unfold arcWeight
    by_cases hd : cutRoot A B x = 0
    · simp [hd]
    · field_simp
  have hk : ∀ x ∈ Icc A B, x ≠ t → (h x - h t) / (x - t) = k x := by
    intro x hx hne
    have hx0 := hA.trans_le hx.1
    have hcx := rationalDensityKernel_continuous hA hB hx0
    have hct := rationalDensityKernel_continuous hA hB ht0
    calc
      _ = angleAverage (fun φ => (cutPolynomial A B x * rationalDensityKernel A B x φ -
          cutPolynomial A B t * rationalDensityKernel A B t φ) / (x - t)) / (2 * π) := by
        rw [angleAverage_div, angleAverage_sub (hcx.const_mul _) (hct.const_mul _),
          angleAverage_mul, angleAverage_mul]
        dsimp [h]
        ring
      _ = k x := by
        congr 1
        apply angleAverage_congr
        intro φ _
        exact rationalDensity_divided hA hB ht0 hx0 hne φ
  have hlim := hilbert_arcsine_divided ht hkc hf hk
  have havg : π * angleAverage (fun θ => k (cutParam A B θ)) =
      (moment A B 1 - sqrt t) / 2 := by
    dsimp [k]
    rw [angleAverage_div, rationalDividedKernel_average_twice hA hAB ht0]
    field_simp
  rwa [havg] at hlim

end CriticalFK.F03
