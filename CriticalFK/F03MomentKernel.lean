import CriticalFK.F03PVArcsine

noncomputable section
open Real MeasureTheory Filter Set
open scoped Topology

namespace CriticalFK.F03

def diskAngleKernel (A B c : ℝ) (p : ℕ) (θ φ : ℝ) : ℝ :=
  (c - arcSqrt A B θ) ^ p *
    ((arcSqrt A B θ ^ 2 - A) * (B - arcSqrt A B θ ^ 2) /
      (arcSqrt A B θ * (arcSqrt A B θ + arcSqrt A B φ)))

lemma arcSqrt_pos_of_angle {A B θ : ℝ} (hA : 0 ≤ A) (hAB : A < B)
    (hθ : θ ∈ Ioo 0 (π / 2)) : 0 < arcSqrt A B θ := by
  unfold arcSqrt
  apply sqrt_pos.mpr
  exact add_pos_of_nonneg_of_pos (mul_nonneg hA (sq_nonneg _))
    (mul_pos (hA.trans_lt hAB) (sq_pos_of_pos (sin_cos_pos_of_angle hθ).1))

/-- The fixed-domain expression for disk moments also applies to the critical cut. -/
theorem diskMoment_angle {A B c : ℝ} (hA : 0 ≤ A) (hAB : A < B) (p : ℕ) :
    diskMoment A B c p =
      angleAverage (fun θ => angleAverage (diskAngleKernel A B c p θ)) / 4 := by
  let g : ℝ → ℝ := fun t => (c - sqrt t) ^ p * inversionDensity A B t / (2 * sqrt t)
  have hp : (0 : ℝ) ≤ π / 2 := by positivity
  have hs := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
    (f := cutParam A B) (f' := fun θ => 2 * (B - A) * sin θ * cos θ)
    (g := g) (a := 0) (b := π / 2) (cutParam_continuous A B).continuousOn
    (fun θ _ => cutParam_hasDerivAt A B θ)
    (by
      intro θ hθ
      rw [min_eq_left hp, max_eq_right hp] at hθ
      obtain ⟨hsi, hco⟩ := sin_cos_pos_of_angle hθ
      positivity)
  rw [cutParam_zero, cutParam_half_pi] at hs
  have point (θ : ℝ) (hθ : θ ∈ Ioo 0 (π / 2)) :
      (g ∘ cutParam A B) θ * (2 * (B - A) * sin θ * cos θ) =
        (1 / (2 * π)) * angleAverage (diskAngleKernel A B c p θ) := by
    have hu := arcSqrt_pos_of_angle hA hAB hθ
    have hU : sqrt (cutParam A B θ) = arcSqrt A B θ := rfl
    have hD : cutRoot A B (cutParam A B θ) = (B - A) * sin θ * cos θ :=
      cutRoot_angle hAB.le ⟨hθ.1.le, hθ.2.le⟩
    have hD2 : (arcSqrt A B θ ^ 2 - A) * (B - arcSqrt A B θ ^ 2) =
        ((B - A) * sin θ * cos θ) ^ 2 := by
      rw [arcSqrt_sq hA hAB.le]
      have hbds := cutParam_mem hAB.le θ
      have hsq := sq_sqrt (mul_nonneg (sub_nonneg.mpr hbds.1) (sub_nonneg.mpr hbds.2))
      change cutRoot A B (cutParam A B θ) ^ 2 = _ at hsq
      rw [hD] at hsq
      exact hsq.symm
    have hav : angleAverage (diskAngleKernel A B c p θ) =
        ((c - arcSqrt A B θ) ^ p *
          ((arcSqrt A B θ ^ 2 - A) * (B - arcSqrt A B θ ^ 2) / arcSqrt A B θ)) *
        angleAverage (fun φ => 1 / (arcSqrt A B φ + arcSqrt A B θ)) := by
      rw [← angleAverage_mul]
      apply angleAverage_congr
      intro φ _
      unfold diskAngleKernel
      simp only [div_eq_mul_inv, mul_inv_rev]
      rw [add_comm (arcSqrt A B φ) (arcSqrt A B θ)]
      ring
    rw [hav, hD2]
    dsimp only [Function.comp_def, g]
    rw [inversionDensity, hU, hD]
    ring
  unfold diskMoment
  change (∫ t in A..B, g t) = _
  rw [← hs]
  calc
    _ = ∫ θ in 0..π / 2, (1 / (2 * π)) * angleAverage (diskAngleKernel A B c p θ) :=
      intervalIntegral.integral_congr_Ioo_of_le hp point
    _ = _ := by
      rw [intervalIntegral.integral_const_mul]
      unfold angleAverage
      ring

lemma disk_kernel_factor_bounds {A B u v : ℝ}
    (hA : 0 ≤ A) (hu : 0 ≤ u) (hv : 0 ≤ v) (hAu : A ≤ u ^ 2) (huB : u ^ 2 ≤ B) :
    0 ≤ (u ^ 2 - A) * (B - u ^ 2) / (u * (u + v)) ∧
      (u ^ 2 - A) * (B - u ^ 2) / (u * (u + v)) ≤ B := by
  have hB : 0 ≤ B := (sq_nonneg u).trans huB
  have hn : 0 ≤ (u ^ 2 - A) * (B - u ^ 2) :=
    mul_nonneg (sub_nonneg.mpr hAu) (sub_nonneg.mpr huB)
  refine ⟨div_nonneg hn (mul_nonneg hu (add_nonneg hu hv)), ?_⟩
  rcases eq_or_lt_of_le hu with h | h
  · rw [← h]
    simpa using hB
  · apply (div_le_iff₀ (mul_pos h (add_pos_of_pos_of_nonneg h hv))).mpr
    have hnle : (u ^ 2 - A) * (B - u ^ 2) ≤ u ^ 2 * B :=
      mul_le_mul (by linarith) (by nlinarith) (sub_nonneg.mpr huB) (sq_nonneg u)
    nlinarith [mul_nonneg hB (mul_nonneg hu hv)]

lemma diskAngleKernel_norm_le {A B c : ℝ} (hA : 0 ≤ A) (hAB : A < B)
    (p : ℕ) (θ φ : ℝ) :
    ‖diskAngleKernel A B c p θ φ‖ ≤ (|c| + sqrt B) ^ p * B := by
  have hu := sqrt_nonneg (A * cos θ ^ 2 + B * sin θ ^ 2)
  have hv := sqrt_nonneg (A * cos φ ^ 2 + B * sin φ ^ 2)
  change 0 ≤ arcSqrt A B θ at hu
  change 0 ≤ arcSqrt A B φ at hv
  have hs := arcSqrt_sq hA hAB.le θ
  have hm := cutParam_mem hAB.le θ
  have hAu : A ≤ arcSqrt A B θ ^ 2 := by rw [hs]; exact hm.1
  have huB : arcSqrt A B θ ^ 2 ≤ B := by rw [hs]; exact hm.2
  obtain ⟨hn, hnb⟩ := disk_kernel_factor_bounds hA hu hv hAu huB
  have hcU : |c - arcSqrt A B θ| ≤ |c| + sqrt B := by
    calc
      _ ≤ |c| + |arcSqrt A B θ| := by simpa using abs_sub_le c 0 (arcSqrt A B θ)
      _ ≤ _ := by rw [abs_of_nonneg hu]; linarith [arcSqrt_upper hA hAB.le θ]
  unfold diskAngleKernel
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg hn]
  exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hcU _) hnb hn (by positivity)

end CriticalFK.F03
