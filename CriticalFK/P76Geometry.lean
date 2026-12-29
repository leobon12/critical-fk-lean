import CriticalFK.F03Density

noncomputable section
open Real MeasureTheory Set

namespace CriticalFK.P76
open F03

lemma angleAverage_strict_mono {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hle : ∀ θ ∈ Icc 0 (π/2), f θ ≤ g θ)
    (hlt : ∃ θ ∈ Icc 0 (π/2), f θ < g θ) : angleAverage f < angleAverage g := by
  have hp : 0 < angleAverage (fun θ => g θ-f θ) := by
    apply mul_pos (by positivity)
    apply intervalIntegral.integral_pos (by positivity) (hg.sub hf).continuousOn
    · intro θ hθ
      exact sub_nonneg.mpr (hle θ ⟨hθ.1.le, hθ.2⟩)
    · obtain ⟨θ, hθ, hlt⟩ := hlt
      exact ⟨θ, hθ, sub_pos.mpr hlt⟩
  have he : angleAverage (fun θ => g θ-f θ) = angleAverage g-angleAverage f := by
    unfold angleAverage
    rw [intervalIntegral.integral_sub (hg.intervalIntegrable _ _) (hf.intervalIntegrable _ _)]
    ring
  rw [he] at hp
  linarith

lemma mean_strict_bounds {A B : ℝ} (hA : 0 < A) (hAB : A < B) :
    sqrt A < moment A B 1 ∧ moment A B 1 < sqrt B := by
  have hs : sqrt A < sqrt B := sqrt_lt_sqrt hA.le hAB
  simp only [moment, zpow_one]
  constructor
  · rw [← angleAverage_const (sqrt A)]
    apply angleAverage_strict_mono continuous_const (arcSqrt_continuous A B)
    · exact fun θ _ => arcSqrt_lower hA.le hAB.le θ
    · refine ⟨π/2, ⟨by positivity, le_rfl⟩, ?_⟩
      simpa [arcSqrt] using hs
  · rw [← angleAverage_const (sqrt B)]
    apply angleAverage_strict_mono (arcSqrt_continuous A B) continuous_const
    · exact fun θ _ => arcSqrt_upper hA.le hAB.le θ
    · exact ⟨0, ⟨le_rfl, by positivity⟩, by simpa [arcSqrt] using hs⟩

lemma mean_ge_midpoint {A B : ℝ} (hA : 0 < A) (hAB : A < B) :
    (sqrt A+sqrt B)/2 ≤ moment A B 1 := by
  have hB : 0 < B := hA.trans hAB
  have hp (θ : ℝ) : sqrt A*cos θ^2 + sqrt B*sin θ^2 ≤ arcSqrt A B θ := by
    have he : (arcSqrt A B θ)^2 - (sqrt A*cos θ^2 + sqrt B*sin θ^2)^2 =
        (sqrt A-sqrt B)^2*cos θ^2*sin θ^2 := by
      rw [arcSqrt_sq hA.le hAB.le]
      linear_combination -(sqrt A^2*cos θ^2 + sqrt B^2*sin θ^2) *
        (cos_sq_add_sin_sq θ) - cos θ^2 * (sq_sqrt hA.le) -
        sin θ^2 * (sq_sqrt hB.le)
    have hn : 0 ≤ (sqrt A-sqrt B)^2*cos θ^2*sin θ^2 := by positivity
    have hu := arcSqrt_pos hA hAB.le θ
    have hv : 0 ≤ sqrt A*cos θ^2 + sqrt B*sin θ^2 := by positivity
    nlinarith
  have he : angleAverage (fun θ => sqrt A*cos θ^2 + sqrt B*sin θ^2) =
      (sqrt A+sqrt B)/2 := by
    unfold angleAverage
    rw [intervalIntegral.integral_add
      ((by fun_prop : Continuous (fun θ => sqrt A*cos θ^2)).intervalIntegrable _ _)
      ((by fun_prop : Continuous (fun θ => sqrt B*sin θ^2)).intervalIntegrable _ _)]
    simp only [intervalIntegral.integral_const_mul, integral_cos_sq, integral_sin_sq,
      cos_pi_div_two, sin_pi_div_two, sin_zero, cos_zero]
    field_simp
    ring
  rw [← he]
  simp only [moment, zpow_one]
  exact angleAverage_mono (by fun_prop) (arcSqrt_continuous A B) (fun θ _ => hp θ)

/-- Geometry of the original-coordinate cut follows from its mean equation. -/
lemma cut_geometry_of_mean {A B q : ℝ} (hA : 0 < A) (hAB : A < B)
    (hmean : moment A B 1 = q) :
    q-sqrt B < 0 ∧ 0 < q-sqrt A ∧ |q-sqrt B| ≤ q-sqrt A ∧ q-sqrt A < q := by
  have hb := mean_strict_bounds hA hAB
  have hm := mean_ge_midpoint hA hAB
  rw [hmean] at hb hm
  refine ⟨by linarith, by linarith, ?_, by linarith [sqrt_pos.mpr hA]⟩
  rw [abs_of_neg (by linarith : q-sqrt B < 0)]
  linarith

end CriticalFK.P76
