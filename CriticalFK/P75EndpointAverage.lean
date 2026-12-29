import CriticalFK.P75EndpointKernel

noncomputable section
open Real MeasureTheory Filter Set
open scoped Topology
namespace CriticalFK.P75
open F03

lemma angleAverage_swap_bounded {f : ℝ → ℝ → ℝ}
    (hf : Measurable (Function.uncurry f)) {C : ℝ}
    (hb : ∀ x y, ‖f x y‖ ≤ C) :
    angleAverage (fun x => angleAverage (f x)) =
      angleAverage (fun y => angleAverage (fun x => f x y)) := by
  unfold angleAverage
  simp_rw [intervalIntegral.integral_const_mul]
  congr 2
  simp_rw [intervalIntegral.integral_of_le (by positivity : (0:ℝ) ≤ π/2)]
  apply integral_integral_swap
  exact Integrable.of_bound hf.aestronglyMeasurable C (ae_of_all _ fun p => hb p.1 p.2)

def criticalResolventKernel (t θ φ : ℝ) : ℝ :=
  cos φ ^ 2 * (cutParam 0 1 θ - t) /
    (cutParam 1 (cutParam 0 1 θ) φ * cutParam 1 t φ)

lemma criticalResolventKernel_bound {t : ℝ} (ht : 0 < t) (θ φ : ℝ) :
    ‖criticalResolventKernel t θ φ‖ ≤ (1+t)/min 1 t := by
  have hx := cutParam_mem (show (0:ℝ) ≤ 1 by norm_num) θ
  have hm : 0 < min 1 t := lt_min zero_lt_one ht
  have hd : min 1 t ≤ cutParam 1 t φ := by
    have h := cutParam_mem (min_le_max : min (1:ℝ) t ≤ max 1 t) φ
    have hc := cos_sq_add_sin_sq φ
    dsimp [cutParam] at *
    nlinarith [mul_nonneg (sub_nonneg.mpr (min_le_left (1:ℝ) t)) (sq_nonneg (cos φ)),
      mul_nonneg (sub_nonneg.mpr (min_le_right (1:ℝ) t)) (sq_nonneg (sin φ))]
  have hD : 0 ≤ cutParam 1 (cutParam 0 1 θ) φ := by
    unfold cutParam
    positivity
  have hc : cos φ^2 ≤ cutParam 1 (cutParam 0 1 θ) φ := by
    simp only [cutParam, one_mul, zero_mul, zero_add]
    exact le_add_of_nonneg_right (by positivity)
  have hxt : |cutParam 0 1 θ - t| ≤ 1+t := by
    rw [abs_le]
    constructor <;> linarith [hx.1, hx.2]
  by_cases hz : cutParam 1 (cutParam 0 1 θ) φ = 0
  · simp only [criticalResolventKernel, hz, zero_mul, div_zero, norm_zero]
    positivity
  have hD' := lt_of_le_of_ne hD (Ne.symm hz)
  rw [criticalResolventKernel, Real.norm_eq_abs, abs_div,
    abs_of_pos (mul_pos hD' (hm.trans_le hd)), abs_mul, abs_of_nonneg (sq_nonneg _)]
  calc
    _ ≤ (cutParam 1 (cutParam 0 1 θ) φ * (1+t)) /
        (cutParam 1 (cutParam 0 1 θ) φ * cutParam 1 t φ) := by
      gcongr
      exact mul_nonneg hD (cutParam_pos zero_lt_one ht φ).le
    _ = (1+t)/cutParam 1 t φ := by field_simp
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) hm hd

lemma criticalDividedKernel_average {t φ : ℝ} (ht : 0 < t)
    (hφ : φ ∈ Ioo 0 (π/2)) :
    angleAverage (fun θ => criticalDividedKernel t (cutParam 0 1 θ) φ) =
      angleAverage (fun θ => criticalResolventKernel t θ φ) := by
  have hc : 0 < cos φ := (sin_cos_pos_of_angle hφ).2
  have hs : sin φ^2 ≠ 0 := pow_ne_zero _ (sin_cos_pos_of_angle hφ).1.ne'
  have htD := cutParam_pos zero_lt_one ht φ
  have he (θ : ℝ) :
      criticalDividedKernel t (cutParam 0 1 θ) φ = cos φ *
        (((0+1-cutParam 0 1 θ-t)*cos φ^2 +
          (0*1-cutParam 0 1 θ*t)*sin φ^2) /
        ((cos φ^2+sin φ^2*cutParam 0 1 θ)*(cos φ^2+sin φ^2*t))) := by
    have hx := (cutParam_mem (show (0:ℝ) ≤ 1 by norm_num) θ).1
    unfold criticalDividedKernel criticalCubicKernel cutParam
    simp only [zero_mul, one_mul, zero_add] at hx ⊢
    rw [max_eq_left (sq_nonneg (sin θ))]
    have hd : cos φ^2+sin θ^2*sin φ^2 ≠ 0 := by positivity
    have hd' : cos φ^2+sin φ^2*sin θ^2 ≠ 0 := by positivity
    have hdt : cos φ^2+t*sin φ^2 ≠ 0 := by positivity
    have hdt' : cos φ^2+sin φ^2*t ≠ 0 := by positivity
    field_simp [hd, hd', hdt, hdt']
    ring
  simp_rw [he]
  rw [angleAverage_mul]
  have h := resolvent_divided_average (A := 0) (B := 1) (a := cos φ^2)
    (b := sin φ^2) (t := t) (by simpa using sq_pos_of_pos hc)
    (by nlinarith [cos_sq_add_sin_sq φ])
    (by simpa only [cutParam, one_mul, mul_comm] using htD) hs
  rw [h]
  have hsqrt : sqrt ((cos φ^2+sin φ^2*0)*(cos φ^2+sin φ^2*1)) = cos φ := by
    simp only [mul_zero, add_zero, mul_one, cos_sq_add_sin_sq, mul_one]
    exact sqrt_sq hc.le
  rw [hsqrt, ← mul_assoc, ← pow_two, ← angleAverage_mul]
  apply angleAverage_congr
  intro θ _
  unfold criticalResolventKernel cutParam
  simp only [one_mul]
  ring

lemma criticalResolventKernel_average {t θ : ℝ} (ht : 0 < t)
    (hθ : θ ∈ Ioo 0 (π/2)) :
    angleAverage (criticalResolventKernel t θ) = sin θ - sqrt t := by
  have hs : 0 < sin θ := (sin_cos_pos_of_angle hθ).1
  have h := angleAverage_sqrt_divided_difference (sq_pos_of_pos hs) ht
  have he : criticalResolventKernel t θ = fun φ => (sin θ^2-t)*
      (cos φ^2/(cutParam 1 (sin θ^2) φ * cutParam 1 t φ)) := by
    funext φ
    unfold criticalResolventKernel cutParam
    ring
  rw [he, angleAverage_mul, h, sqrt_sq hs.le]
  have hne : sin θ + sqrt t ≠ 0 := by positivity
  field_simp
  nlinarith [sq_sqrt ht.le]

lemma criticalDividedKernel_average_twice {t : ℝ} (ht : 0 < t) :
    angleAverage (fun θ => angleAverage (criticalDividedKernel t (cutParam 0 1 θ))) =
      2/π - sqrt t := by
  have hK : Continuous (Function.uncurry
      (fun θ φ => criticalDividedKernel t (cutParam 0 1 θ) φ)) :=
    (criticalDividedKernel_continuous ht).comp
      (((cutParam_continuous 0 1).comp continuous_fst).prodMk continuous_snd)
  rw [angleAverage_swap hK]
  calc
    _ = angleAverage (fun φ => angleAverage (fun θ => criticalResolventKernel t θ φ)) := by
      apply angleAverage_congr_Ioo
      exact fun φ hφ => criticalDividedKernel_average ht hφ
    _ = angleAverage (fun θ => angleAverage (criticalResolventKernel t θ)) := by
      symm
      apply angleAverage_swap_bounded
      · unfold criticalResolventKernel cutParam Function.uncurry
        fun_prop
      · exact criticalResolventKernel_bound ht
    _ = angleAverage (fun θ => sin θ - sqrt t) := by
      apply angleAverage_congr_Ioo
      exact fun θ hθ => criticalResolventKernel_average ht hθ
    _ = _ := by
      rw [angleAverage_sub continuous_sin continuous_const, angleAverage_const]
      simp [angleAverage, integral_sin]

end CriticalFK.P75
