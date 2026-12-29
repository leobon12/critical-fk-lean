import IGBlueprint.Lib.N30_2AnnulusEnergy

/-! P209: the push-forward of area on a small ball by the distance to a point `z`. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped ENNReal
namespace CriticalFK.P209

theorem angle_bound {r s ρ θ : ℝ} (hs : 0 < s) (hρs : ρ ≤ s / 2) (hr : s / 2 < r)
    (hθ : |θ| ≤ Real.pi) (h : ‖circleMap 0 r θ - (s : ℂ)‖ < ρ) : |θ| < Real.pi * ρ / s := by
  have hpi := Real.pi_pos
  have hρ : 0 < ρ := (norm_nonneg _).trans_lt h
  have h1 : ‖circleMap 0 r θ - (s : ℂ)‖ ^ 2 = (r * Real.cos θ - s) ^ 2 + (r * Real.sin θ) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp [circleMap, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    ring
  have h2 : (r * Real.cos θ - s) ^ 2 + (r * Real.sin θ) ^ 2 < ρ ^ 2 := by
    rw [← h1]; exact pow_lt_pow_left₀ h (norm_nonneg _) two_ne_zero
  have h3 := Real.cos_le_one_sub_mul_cos_sq hθ
  have h4 := Real.sin_sq_add_cos_sq θ
  have h5 : 2 * r * s * (1 - Real.cos θ) < ρ ^ 2 := by
    have h' : (r * Real.cos θ - s) ^ 2 + (r * Real.sin θ) ^ 2 =
        (r - s) ^ 2 + 2 * r * s * (1 - Real.cos θ) := by linear_combination r ^ 2 * h4
    linarith [sq_nonneg (r - s)]
  have h6 : s ^ 2 * (2 / Real.pi ^ 2 * θ ^ 2) < ρ ^ 2 := by
    have : 0 ≤ 1 - Real.cos θ := by linarith [Real.cos_le_one θ]
    have h7 : s ^ 2 * (1 - Real.cos θ) ≤ 2 * r * s * (1 - Real.cos θ) :=
      mul_le_mul_of_nonneg_right (by nlinarith) this
    have h8 : s ^ 2 * (2 / Real.pi ^ 2 * θ ^ 2) ≤ s ^ 2 * (1 - Real.cos θ) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  refine abs_lt_of_sq_lt_sq ?_ (by positivity)
  have h9 : s ^ 2 * θ ^ 2 * 2 < ρ ^ 2 * Real.pi ^ 2 := by
    have := (mul_lt_mul_of_pos_right h6 (by positivity : 0 < Real.pi ^ 2))
    calc _ = s ^ 2 * (2 / Real.pi ^ 2 * θ ^ 2) * Real.pi ^ 2 := by field_simp
      _ < _ := this
  rw [div_pow, lt_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg (s * θ)]

theorem push_centred {s ρ : ℝ} (hs : 0 < s) (hρs : ρ ≤ s / 2) {H : ℝ → ℝ≥0∞} (hH : Measurable H) :
    ∫⁻ w in ball (s : ℂ) ρ, H ‖w‖ ≤
      ENNReal.ofReal (4 * Real.pi * ρ) * ∫⁻ r in Ioo (s - ρ) (s + ρ), H r := by
  have hpi := Real.pi_pos
  rcases le_or_gt ρ 0 with h0 | hρ
  · rw [ball_eq_empty.2 h0]; simp
  have hF : Measurable ((ball (s : ℂ) ρ).indicator fun w => H ‖w‖) :=
    (hH.comp measurable_norm).indicator measurableSet_ball
  rw [← lintegral_indicator measurableSet_ball,
    IGBlueprint.Lib.N30_2AnnulusEnergy.lintegral_polar_radius 0 hF,
    ← lintegral_const_mul _ hH, ← lintegral_indicator measurableSet_Ioo]
  refine (setLIntegral_mono' measurableSet_Ioi fun r hr => ?_).trans (setLIntegral_le_lintegral _ _)
  have hr0 : 0 < r := hr
  have hn : ∀ θ : ℝ, ‖circleMap 0 r θ‖ = r := fun θ => by simp [abs_of_pos hr0]
  by_cases hrI : r ∈ Ioo (s - ρ) (s + ρ)
  · rw [indicator_of_mem hrI]
    obtain ⟨hrl, hru⟩ := mem_Ioo.1 hrI
    have hrs : s / 2 < r := by linarith
    have hle : ∀ θ ∈ Ioo (-Real.pi) Real.pi,
        ENNReal.ofReal r * (ball (s : ℂ) ρ).indicator (fun w => H ‖w‖) (circleMap 0 r θ) ≤
        (Ioo (-(Real.pi * ρ / s)) (Real.pi * ρ / s)).indicator
          (fun _ => ENNReal.ofReal r * H r) θ := fun θ hθ => by
      by_cases hb : circleMap 0 r θ ∈ ball (s : ℂ) ρ
      · have h1 := angle_bound (r := r) (ρ := ρ) (θ := θ) hs hρs hrs (abs_le.2 ⟨hθ.1.le, hθ.2.le⟩)
          (by rwa [mem_ball, dist_eq_norm] at hb)
        rw [indicator_of_mem hb, indicator_of_mem (show θ ∈ Ioo _ _ from abs_lt.1 h1), hn]
      · rw [indicator_of_notMem hb, mul_zero]; exact zero_le
    refine (setLIntegral_mono' measurableSet_Ioo hle).trans
      ((setLIntegral_le_lintegral _ _).trans ?_)
    rw [lintegral_indicator measurableSet_Ioo, setLIntegral_const, Real.volume_Ioo, mul_right_comm,
      ← ENNReal.ofReal_mul hr0.le]
    refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
    have h2 : r ≤ 2 * s := by linarith
    calc r * (Real.pi * ρ / s - -(Real.pi * ρ / s)) = r / s * (2 * Real.pi * ρ) := by ring
      _ ≤ 2 * (2 * Real.pi * ρ) :=
        mul_le_mul_of_nonneg_right ((div_le_iff₀ hs).2 h2) (by positivity)
      _ = _ := by ring
  · have : ∀ θ : ℝ, (ball (s : ℂ) ρ).indicator (fun w => H ‖w‖) (circleMap 0 r θ) = 0 := fun θ => by
      refine indicator_of_notMem (fun hb => hrI ?_) _
      rw [mem_ball, dist_eq_norm] at hb
      have h1 := abs_norm_sub_norm_le (circleMap 0 r θ) (s : ℂ)
      rw [hn, Complex.norm_real, Real.norm_of_nonneg hs.le] at h1
      have h2 := abs_lt.1 (h1.trans_lt hb)
      exact ⟨by linarith [h2.1], by linarith [h2.2]⟩
    simp only [this, mul_zero, lintegral_zero]
    exact zero_le

/-- Area on `ball w₀ ρ`, seen by the distance to `z`, has density at most `4 π ρ`. -/
theorem push_ball {z w₀ : ℂ} {ρ : ℝ} (hs : 0 < ‖w₀ - z‖) (hρs : ρ ≤ ‖w₀ - z‖ / 2)
    {H : ℝ → ℝ≥0∞} (hH : Measurable H) :
    ∫⁻ w in ball w₀ ρ, H ‖w - z‖ ≤ ENNReal.ofReal (4 * Real.pi * ρ) *
      ∫⁻ r in Ioo (‖w₀ - z‖ - ρ) (‖w₀ - z‖ + ρ), H r := by
  refine le_trans (le_of_eq ?_) (push_centred hs hρs hH)
  set s := ‖w₀ - z‖
  let u : Circle := ⟨(w₀ - z) / s, mem_sphere_zero_iff_norm.2 (by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hs.le, div_self hs.ne'])⟩
  have hu : (u : ℂ) * s = w₀ - z := by
    show (w₀ - z) / s * s = _
    rw [div_mul_cancel₀]; exact_mod_cast hs.ne'
  have hF : Measurable ((ball w₀ ρ).indicator fun w => H ‖w - z‖) :=
    (hH.comp (measurable_id.sub_const z).norm).indicator measurableSet_ball
  have hmp := (rotation u).measurePreserving
  rw [← lintegral_indicator measurableSet_ball, ← lintegral_indicator measurableSet_ball,
    ← lintegral_add_left_eq_self _ z,
    ← hmp.lintegral_comp (f := fun x => (ball w₀ ρ).indicator (fun w => H ‖w - z‖) (z + x))
      (hF.comp (measurable_const_add z))]
  refine lintegral_congr fun w => ?_
  have e : z + rotation u w - w₀ = u * (w - s) := by
    rw [rotation_apply, mul_sub, hu]; ring
  have hm : z + rotation u w ∈ ball w₀ ρ ↔ w ∈ ball (s : ℂ) ρ := by
    rw [mem_ball, mem_ball, dist_eq_norm, dist_eq_norm, e, norm_mul, Circle.norm_coe, one_mul]
  have hn : ‖z + rotation u w - z‖ = ‖w‖ := by
    rw [add_sub_cancel_left, rotation_apply, norm_mul, Circle.norm_coe, one_mul]
  by_cases h : w ∈ ball (s : ℂ) ρ
  · rw [indicator_of_mem (hm.2 h), indicator_of_mem h, hn]
  · rw [indicator_of_notMem fun h' => h (hm.1 h'), indicator_of_notMem h]

end CriticalFK.P209
