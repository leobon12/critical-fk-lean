import CriticalFK.F03SqrtKernel

noncomputable section
open Real MeasureTheory Filter Set
open scoped Topology

namespace CriticalFK.F03

lemma affine_cutParam (A B a b θ : ℝ) :
    a + b * cutParam A B θ = cutParam (a + b * A) (a + b * B) θ := by
  unfold cutParam
  linear_combination -a * (cos_sq_add_sin_sq θ)

lemma angleAverage_affine_resolvent {A B a b : ℝ}
    (hA : 0 < a + b * A) (hB : 0 < a + b * B) :
    angleAverage (fun θ => 1 / (a + b * cutParam A B θ)) =
      1 / sqrt ((a + b * A) * (a + b * B)) := by
  simp_rw [affine_cutParam]
  exact angleAverage_resolvent hA hB

lemma nested_cutParam (A B θ φ : ℝ) :
    cutParam 1 (cutParam A B θ) φ =
      cutParam (cutParam 1 A φ) (cutParam 1 B φ) θ := by
  convert! affine_cutParam A B (cos φ ^ 2) (sin φ ^ 2) θ using 1 <;>
    unfold cutParam <;> ring

lemma angleAverage_nested_resolvent {A B : ℝ} (hA : 0 < A) (hB : 0 < B) (φ : ℝ) :
    angleAverage (fun θ => 1 / cutParam 1 (cutParam A B θ) φ) =
      1 / sqrt (cutParam 1 A φ * cutParam 1 B φ) := by
  simp_rw [nested_cutParam]
  exact angleAverage_resolvent (cutParam_pos zero_lt_one hA φ) (cutParam_pos zero_lt_one hB φ)

def rationalDensityKernel (A B t φ : ℝ) : ℝ :=
  cos φ ^ 2 / (cutParam 1 t φ * sqrt (cutParam 1 A φ * cutParam 1 B φ))

lemma rationalDensityKernel_continuous {A B t : ℝ}
    (hA : 0 < A) (hB : 0 < B) (ht : 0 < t) : Continuous (rationalDensityKernel A B t) := by
  unfold rationalDensityKernel
  apply Continuous.div
  · fun_prop
  · unfold cutParam; fun_prop
  · intro φ
    exact mul_ne_zero (cutParam_pos zero_lt_one ht φ).ne'
      (sqrt_pos.mpr (mul_pos (cutParam_pos zero_lt_one hA φ) (cutParam_pos zero_lt_one hB φ))).ne'

lemma inversionDensity_rational {A B t : ℝ}
    (hA : 0 < A) (hAB : A < B) (ht : 0 < t) :
    inversionDensity A B t = cutRoot A B t / (2 * π) *
      angleAverage (rationalDensityKernel A B t) := by
  have hB := hA.trans hAB
  let K : ℝ → ℝ → ℝ := fun θ φ =>
    cos φ ^ 2 / (cutParam 1 (cutParam A B θ) φ * cutParam 1 t φ)
  have hK : Continuous (Function.uncurry K) := by
    unfold K Function.uncurry
    apply Continuous.div
    · fun_prop
    · unfold cutParam; fun_prop
    · intro p
      exact mul_ne_zero
        (cutParam_pos zero_lt_one (cutParam_pos hA hB p.1) p.2).ne'
        (cutParam_pos zero_lt_one ht p.2).ne'
  have hinner (θ : ℝ) : 1 / (arcSqrt A B θ + sqrt t) = angleAverage (K θ) := by
    exact (angleAverage_sqrt_divided_difference (cutParam_pos hA hB θ) ht).symm
  have houter (φ : ℝ) : angleAverage (fun θ => K θ φ) = rationalDensityKernel A B t φ := by
    have he : (fun θ => K θ φ) =
        (fun θ => (cos φ ^ 2 / cutParam 1 t φ) * (1 / cutParam 1 (cutParam A B θ) φ)) := by
      funext θ
      dsimp [K]
      ring
    rw [he, angleAverage_mul, angleAverage_nested_resolvent hA hB]
    unfold rationalDensityKernel
    ring
  unfold inversionDensity
  congr 1
  simp_rw [hinner]
  rw [angleAverage_swap hK]
  simp_rw [houter]

def cutPolynomial (A B x : ℝ) : ℝ := (x - A) * (B - x)

def rationalDividedKernel (A B t x φ : ℝ) : ℝ :=
  cos φ ^ 2 * ((A + B - x - t) * cos φ ^ 2 + (A * B - x * t) * sin φ ^ 2) /
    (sqrt (cutParam 1 A φ * cutParam 1 B φ) * cutParam 1 x φ * cutParam 1 t φ)

lemma rationalDensity_divided {A B t x : ℝ}
    (hA : 0 < A) (hB : 0 < B) (ht : 0 < t) (hx : 0 < x) (hne : x ≠ t) (φ : ℝ) :
    (cutPolynomial A B x * rationalDensityKernel A B x φ -
      cutPolynomial A B t * rationalDensityKernel A B t φ) / (x - t) =
      rationalDividedKernel A B t x φ := by
  have hDx := (cutParam_pos zero_lt_one hx φ).ne'
  have hDt := (cutParam_pos zero_lt_one ht φ).ne'
  have hG := (sqrt_pos.mpr (mul_pos (cutParam_pos zero_lt_one hA φ)
    (cutParam_pos zero_lt_one hB φ))).ne'
  unfold rationalDensityKernel rationalDividedKernel
  field_simp [hDx, hDt, hG, sub_ne_zero.mpr hne]
  unfold cutPolynomial cutParam
  ring

lemma rationalDividedKernel_average_continuousOn {A B t : ℝ}
    (hA : 0 < A) (hB : 0 < B) (ht : 0 < t) :
    ContinuousOn (fun x => angleAverage (rationalDividedKernel A B t x)) (Icc A B) := by
  let K : ℝ → ℝ → ℝ := fun x φ => rationalDividedKernel A B t (max x A) φ
  have hK : Continuous (Function.uncurry K) := by
    unfold K rationalDividedKernel Function.uncurry
    apply Continuous.div
    · fun_prop
    · unfold cutParam; fun_prop
    · intro p
      have hx : 0 < max p.1 A := hA.trans_le (le_max_right _ _)
      exact mul_ne_zero (mul_ne_zero
        (sqrt_pos.mpr (mul_pos (cutParam_pos zero_lt_one hA p.2)
          (cutParam_pos zero_lt_one hB p.2))).ne'
        (cutParam_pos zero_lt_one hx p.2).ne')
        (cutParam_pos zero_lt_one ht p.2).ne'
  have hc : Continuous (fun x => angleAverage (K x)) := by
    unfold angleAverage
    exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hK 0 (π / 2)).const_mul _
  apply hc.continuousOn.congr
  intro x hx
  simp only [K, max_eq_left hx.1]

end CriticalFK.F03
