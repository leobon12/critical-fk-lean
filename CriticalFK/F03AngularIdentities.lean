import CriticalFK.F03RootAverageDerivative

noncomputable section
open Real MeasureTheory Filter Set
open scoped Topology

namespace CriticalFK.F03

lemma arcSqrt_angle_hasDerivAt {A B : ℝ} (hA : 0 < A) (hAB : A < B) (θ : ℝ) :
    HasDerivAt (arcSqrt A B) ((B - A) * sin θ * cos θ / arcSqrt A B θ) θ := by
  have h := (cutParam_hasDerivAt A B θ).sqrt (cutParam_pos hA (hA.trans hAB) θ).ne'
  convert! h using 1
  dsimp [arcSqrt, cutParam]
  ring

/-- Integration by parts in the angle coordinate. Both boundary terms vanish. -/
lemma angleAverage_angular_derivative {A B : ℝ} (hA : 0 < A) (hAB : A < B)
    {G G' : ℝ → ℝ} (hG : ContinuousOn G (Ioi 0)) (hG' : ContinuousOn G' (Ioi 0))
    (hder : ∀ x, 0 < x → HasDerivAt G (G' x) x) :
    angleAverage (fun θ => (cos θ ^ 2 - sin θ ^ 2) * G (arcSqrt A B θ) +
      (B - A) * sin θ ^ 2 * cos θ ^ 2 * G' (arcSqrt A B θ) / arcSqrt A B θ) = 0 := by
  have hu := arcSqrt_continuous A B
  have hp := arcSqrt_pos hA hAB.le
  have hg := hG.comp_continuous hu (fun θ => hp θ)
  have hg' := hG'.comp_continuous hu (fun θ => hp θ)
  have hc : Continuous (fun θ => (cos θ ^ 2 - sin θ ^ 2) * G (arcSqrt A B θ) +
      (B - A) * sin θ ^ 2 * cos θ ^ 2 * G' (arcSqrt A B θ) / arcSqrt A B θ) := by
    exact ((by fun_prop : Continuous (fun θ : ℝ => cos θ ^ 2 - sin θ ^ 2)).mul hg).add
      (((by fun_prop : Continuous (fun θ : ℝ => (B - A) * sin θ ^ 2 * cos θ ^ 2)).mul hg').div
        hu (fun θ => (hp θ).ne'))
  have hd (θ : ℝ) := ((hasDerivAt_sin θ).mul (hasDerivAt_cos θ)).mul
    ((hder _ (hp θ)).comp θ (arcSqrt_angle_hasDerivAt hA hAB θ))
  have hd' (θ : ℝ) : HasDerivAt (fun θ => sin θ * cos θ * G (arcSqrt A B θ))
      ((cos θ ^ 2 - sin θ ^ 2) * G (arcSqrt A B θ) +
        (B - A) * sin θ ^ 2 * cos θ ^ 2 * G' (arcSqrt A B θ) / arcSqrt A B θ) θ := by
    convert! hd θ using 1 <;> simp only [Pi.mul_apply, Function.comp_def] <;> ring
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := 0) (b := π / 2) (fun θ _ => hd' θ) (hc.intervalIntegrable _ _)
  simp only [sin_zero, sin_pi_div_two, cos_pi_div_two, mul_zero, zero_mul, sub_self] at hi
  simp only [angleAverage, hi, mul_zero]

lemma angular_inverse_identity {A B : ℝ} (hA : 0 < A) (hAB : A < B) :
    angleAverage (fun θ => cos θ ^ 2 / arcSqrt A B θ) =
      moment A B (-1) - A * angleAverage (fun θ => cos θ ^ 2 / arcSqrt A B θ ^ 3) := by
  have hp := arcSqrt_pos hA hAB.le
  have hu := arcSqrt_continuous A B
  have hc : Continuous (fun θ => cos θ ^ 2 / arcSqrt A B θ ^ 3) :=
    Continuous.div (by fun_prop) (hu.pow 3) (fun θ => pow_ne_zero _ (hp θ).ne')
  have ha : Continuous (fun θ => cos θ ^ 2 / arcSqrt A B θ) :=
    Continuous.div (by fun_prop) hu (fun θ => (hp θ).ne')
  have hi := angleAverage_angular_derivative hA hAB
    (G := fun x => 1 / x) (G' := fun x => -1 / x ^ 2)
    (continuousOn_const.div continuousOn_id (fun x hx => hx.ne'))
    (continuousOn_const.div (continuousOn_id.pow 2) (fun x hx => pow_ne_zero _ hx.ne'))
    (fun x hx => by simpa only [div_eq_mul_inv, neg_mul, one_mul] using hasDerivAt_inv hx.ne')
  have he : angleAverage (fun θ => (cos θ ^ 2 - sin θ ^ 2) * (1 / arcSqrt A B θ) +
      (B - A) * sin θ ^ 2 * cos θ ^ 2 * (-1 / arcSqrt A B θ ^ 2) / arcSqrt A B θ) =
      angleAverage (fun θ => cos θ ^ 2 / arcSqrt A B θ - 1 / arcSqrt A B θ +
        A * (cos θ ^ 2 / arcSqrt A B θ ^ 3)) := by
    apply angleAverage_congr
    intro θ _
    have hs := arcSqrt_sq hA.le hAB.le θ
    have ht := cos_sq_add_sin_sq θ
    field_simp [(hp θ).ne']
    linear_combination cos θ ^ 2 * hs +
      (A * cos θ ^ 2 - arcSqrt A B θ ^ 2) * ht
  have hsub : Continuous (fun θ => cos θ ^ 2 / arcSqrt A B θ - 1 / arcSqrt A B θ) := by
    convert! ha.sub (arcSqrt_inv_continuous hA hAB.le) using 1
  rw [he, angleAverage_add hsub (hc.const_mul A),
    angleAverage_sub ha (arcSqrt_inv_continuous hA hAB.le), angleAverage_mul] at hi
  simpa only [moment, zpow_neg_one, ← one_div] using (show
    angleAverage (fun θ => cos θ ^ 2 / arcSqrt A B θ) =
      angleAverage (fun θ => 1 / arcSqrt A B θ) -
        A * angleAverage (fun θ => cos θ ^ 2 / arcSqrt A B θ ^ 3) by linarith)

end CriticalFK.F03
