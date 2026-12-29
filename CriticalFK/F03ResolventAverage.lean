import CriticalFK.F03RationalDensity

noncomputable section
open Real MeasureTheory Filter Set
open scoped Topology

namespace CriticalFK.F03

lemma angleAverage_affine_resolvent_first {A B a b : ℝ}
    (hA : 0 < a + b * A) (hB : 0 < a + b * B) (hb : b ≠ 0) :
    angleAverage (fun θ => cutParam A B θ / (a + b * cutParam A B θ)) =
      (1 - a / sqrt ((a + b * A) * (a + b * B))) / b := by
  have hpos (θ : ℝ) : 0 < a + b * cutParam A B θ := by
    rw [affine_cutParam]
    exact cutParam_pos hA hB θ
  have hcont : Continuous (fun θ => 1 / (a + b * cutParam A B θ)) :=
    continuous_const.div (continuous_const.add ((cutParam_continuous A B).const_mul b)) (fun θ => (hpos θ).ne')
  have he (θ : ℝ) : cutParam A B θ / (a + b * cutParam A B θ) =
      (1 - a * (1 / (a + b * cutParam A B θ))) / b := by
    have hp : a + cutParam A B θ * b ≠ 0 := by nlinarith [hpos θ]
    field_simp [hb, hp, (hpos θ).ne']
    ring
  simp_rw [he]
  rw [angleAverage_div, angleAverage_sub continuous_const (hcont.const_mul a),
    angleAverage_const, angleAverage_mul, angleAverage_affine_resolvent hA hB]
  ring

lemma resolvent_divided_average {A B a b t : ℝ}
    (hA : 0 < a + b * A) (hB : 0 < a + b * B)
    (ht : 0 < a + b * t) (hb : b ≠ 0) :
    angleAverage (fun θ =>
      ((A + B - cutParam A B θ - t) * a + (A * B - cutParam A B θ * t) * b) /
        ((a + b * cutParam A B θ) * (a + b * t))) =
      sqrt ((a + b * A) * (a + b * B)) *
        angleAverage (fun θ => (cutParam A B θ - t) /
          ((a + b * cutParam A B θ) * (a + b * t))) := by
  let G := sqrt ((a + b * A) * (a + b * B))
  let C := a * (A + B - t) + b * A * B
  have hG : 0 < G := sqrt_pos.mpr (mul_pos hA hB)
  have hsq : G ^ 2 = (a + b * A) * (a + b * B) := sq_sqrt (mul_pos hA hB).le
  have hpos (θ : ℝ) : 0 < a + b * cutParam A B θ := by
    rw [affine_cutParam]
    exact cutParam_pos hA hB θ
  have hci : Continuous (fun θ => 1 / (a + b * cutParam A B θ)) :=
    continuous_const.div (continuous_const.add ((cutParam_continuous A B).const_mul b)) (fun θ => (hpos θ).ne')
  have hcx : Continuous (fun θ => cutParam A B θ / (a + b * cutParam A B θ)) :=
    (cutParam_continuous A B).div (continuous_const.add ((cutParam_continuous A B).const_mul b)) (fun θ => (hpos θ).ne')
  have heL (θ : ℝ) :
      ((A + B - cutParam A B θ - t) * a + (A * B - cutParam A B θ * t) * b) /
        ((a + b * cutParam A B θ) * (a + b * t)) =
      C / (a + b * t) * (1 / (a + b * cutParam A B θ)) -
        cutParam A B θ / (a + b * cutParam A B θ) := by
    dsimp [C]
    have hp : a + cutParam A B θ * b ≠ 0 := by nlinarith [hpos θ]
    have hpt : a + t * b ≠ 0 := by nlinarith [ht]
    field_simp [ht.ne', hpt, hp, (hpos θ).ne']
    ring
  have heR (θ : ℝ) : (cutParam A B θ - t) /
      ((a + b * cutParam A B θ) * (a + b * t)) =
      (cutParam A B θ / (a + b * cutParam A B θ) -
        t * (1 / (a + b * cutParam A B θ))) / (a + b * t) := by
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  simp_rw [heL, heR]
  rw [angleAverage_sub (hci.const_mul _) hcx, angleAverage_mul,
    angleAverage_div, angleAverage_sub hcx (hci.const_mul t), angleAverage_mul,
    angleAverage_affine_resolvent hA hB, angleAverage_affine_resolvent_first hA hB hb]
  change C / (a + b * t) * (1 / G) - (1 - a / G) / b =
    G * (((1 - a / G) / b - t * (1 / G)) / (a + b * t))
  field_simp [hG.ne', hb, ht.ne']
  dsimp [C]
  nlinarith [hsq]

lemma rationalDividedKernel_average {A B t φ : ℝ}
    (hA : 0 < A) (hB : 0 < B) (ht : 0 < t) (hφ : φ ∈ Ioo 0 (π / 2)) :
    angleAverage (fun θ => rationalDividedKernel A B t (cutParam A B θ) φ) =
      angleAverage (fun θ => cos φ ^ 2 * (cutParam A B θ - t) /
        (cutParam 1 (cutParam A B θ) φ * cutParam 1 t φ)) := by
  let G := sqrt (cutParam 1 A φ * cutParam 1 B φ)
  have hG : G ≠ 0 := (sqrt_pos.mpr (mul_pos
    (cutParam_pos zero_lt_one hA φ) (cutParam_pos zero_lt_one hB φ))).ne'
  have hb : sin φ ^ 2 ≠ 0 := pow_ne_zero _ (sin_cos_pos_of_angle hφ).1.ne'
  have h := resolvent_divided_average
    (a := cos φ ^ 2) (b := sin φ ^ 2) (A := A) (B := B) (t := t)
    (by simpa only [cutParam, one_mul, mul_comm] using cutParam_pos zero_lt_one hA φ)
    (by simpa only [cutParam, one_mul, mul_comm] using cutParam_pos zero_lt_one hB φ)
    (by simpa only [cutParam, one_mul, mul_comm] using cutParam_pos zero_lt_one ht φ) hb
  have heL (θ : ℝ) : rationalDividedKernel A B t (cutParam A B θ) φ =
      (cos φ ^ 2 / G) *
        (((A + B - cutParam A B θ - t) * cos φ ^ 2 +
          (A * B - cutParam A B θ * t) * sin φ ^ 2) /
        ((cos φ ^ 2 + sin φ ^ 2 * cutParam A B θ) * (cos φ ^ 2 + sin φ ^ 2 * t))) := by
    unfold rationalDividedKernel G cutParam
    simp only [one_mul, div_eq_mul_inv, mul_inv_rev]
    ring
  have heR (θ : ℝ) : cos φ ^ 2 * (cutParam A B θ - t) /
      (cutParam 1 (cutParam A B θ) φ * cutParam 1 t φ) =
      cos φ ^ 2 * ((cutParam A B θ - t) /
        ((cos φ ^ 2 + sin φ ^ 2 * cutParam A B θ) * (cos φ ^ 2 + sin φ ^ 2 * t))) := by
    unfold cutParam
    simp only [one_mul, div_eq_mul_inv, mul_inv_rev]
    ring
  simp_rw [heL, heR]
  rw [angleAverage_mul, angleAverage_mul, h]
  have heG : sqrt ((cos φ ^ 2 + sin φ ^ 2 * A) * (cos φ ^ 2 + sin φ ^ 2 * B)) = G := by
    congr 1
    unfold cutParam
    ring
  rw [heG, ← mul_assoc, div_mul_cancel₀ _ hG]

end CriticalFK.F03
