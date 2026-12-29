import CriticalFK.F03ResolventIntegral

noncomputable section
open Real MeasureTheory Filter Set
open scoped Topology

namespace CriticalFK.F03

lemma angleAverage_sub {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    angleAverage (fun θ => f θ - g θ) = angleAverage f - angleAverage g := by
  unfold angleAverage
  rw [intervalIntegral.integral_sub (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _)]
  ring

lemma angleAverage_sqrt_resolvent {s : ℝ} (hs : 0 < s) :
    angleAverage (fun θ => s / cutParam 1 s θ) = sqrt s := by
  have he : (fun θ => s / cutParam 1 s θ) = (fun θ => s * (1 / cutParam 1 s θ)) := by
    funext θ; ring
  rw [he, angleAverage_mul, angleAverage_resolvent zero_lt_one hs, one_mul]
  have hsq := sq_sqrt hs.le
  have hne := (sqrt_pos.mpr hs).ne'
  field_simp
  nlinarith [hsq]

lemma angleAverage_sqrt_divided_difference_ne {s t : ℝ}
    (hs : 0 < s) (ht : 0 < t) (hne : s ≠ t) :
    angleAverage (fun θ => cos θ ^ 2 / (cutParam 1 s θ * cutParam 1 t θ)) =
      1 / (sqrt s + sqrt t) := by
  have hcs : Continuous (fun θ => s / cutParam 1 s θ) :=
    continuous_const.div (cutParam_continuous _ _) (fun θ => (cutParam_pos zero_lt_one hs θ).ne')
  have hct : Continuous (fun θ => t / cutParam 1 t θ) :=
    continuous_const.div (cutParam_continuous _ _) (fun θ => (cutParam_pos zero_lt_one ht θ).ne')
  have he (θ : ℝ) : cos θ ^ 2 / (cutParam 1 s θ * cutParam 1 t θ) =
      (s / cutParam 1 s θ - t / cutParam 1 t θ) / (s - t) := by
    have hsD := (cutParam_pos zero_lt_one hs θ).ne'
    have htD := (cutParam_pos zero_lt_one ht θ).ne'
    field_simp [hsD, htD, sub_ne_zero.mpr hne]
    unfold cutParam
    ring
  simp_rw [he]
  rw [angleAverage_div, angleAverage_sub hcs hct,
    angleAverage_sqrt_resolvent hs, angleAverage_sqrt_resolvent ht]
  have hsum : sqrt s + sqrt t ≠ 0 := ne_of_gt (add_pos (sqrt_pos.mpr hs) (sqrt_pos.mpr ht))
  field_simp
  nlinarith [sq_sqrt hs.le, sq_sqrt ht.le]

/-- The continuous version includes the coincident-parameter case. -/
lemma angleAverage_sqrt_divided_difference {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    angleAverage (fun θ => cos θ ^ 2 / (cutParam 1 s θ * cutParam 1 t θ)) =
      1 / (sqrt s + sqrt t) := by
  by_cases hne : s ≠ t
  · exact angleAverage_sqrt_divided_difference_ne hs ht hne
  have heq : s = t := not_ne_iff.mp hne
  subst s
  let K : ℝ → ℝ → ℝ := fun x θ =>
    cos θ ^ 2 / (cutParam 1 (max x (t / 2)) θ * cutParam 1 t θ)
  have hmax (x : ℝ) : 0 < max x (t / 2) := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have hK : Continuous (Function.uncurry K) := by
    unfold K cutParam Function.uncurry
    apply Continuous.div
    · fun_prop
    · fun_prop
    · intro p
      exact mul_ne_zero (cutParam_pos zero_lt_one (hmax p.1) p.2).ne'
        (cutParam_pos zero_lt_one ht p.2).ne'
  have hc : Continuous (fun x => angleAverage (K x)) := by
    unfold angleAverage
    exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hK 0 (π / 2)).const_mul _
  have hr : Continuous (fun x => 1 / (sqrt (max x (t / 2)) + sqrt t)) := by
    apply continuous_const.div (by fun_prop)
    intro x
    exact ne_of_gt (add_pos (sqrt_pos.mpr (hmax x)) (sqrt_pos.mpr ht))
  have he : (fun x => angleAverage (K x)) =ᶠ[𝓝[≠] t]
      (fun x => 1 / (sqrt (max x (t / 2)) + sqrt t)) := by
    filter_upwards [self_mem_nhdsWithin,
      (eventually_gt_nhds (show t / 2 < t by linarith)).filter_mono nhdsWithin_le_nhds] with x hx hxgt
    have hxt : x ≠ t := hx
    dsimp [K]
    rw [max_eq_left hxgt.le]
    exact angleAverage_sqrt_divided_difference_ne (by linarith) ht hxt
  have heq := tendsto_nhds_unique
    (hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    ((hr.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' he.symm)
  simpa only [K, max_eq_left (show t / 2 ≤ t by linarith)] using heq

end CriticalFK.F03
