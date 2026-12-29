import CriticalFK.F02Scaling
import CriticalFK.F02HankelKernel

/-! Rescaled integrands and their uniform norm bounds on the rays and the
small circular indentation. -/

noncomputable section

open Complex

namespace CriticalFK.F02

def rescaledValue (f : ℂ → ℂ) (α β : ℝ) (n : ℕ) (w : ℂ) : ℂ :=
  f (1 + w / n) / (singularityScale α β n : ℂ)

def rescaledRayIntegrand (f : ℂ → ℂ) (α β : ℝ) (n : ℕ) (u : ℂ) (t : ℝ) : ℂ :=
  u * rescaledValue f α β n ((t : ℂ) * u) *
    ((1 + ((t / n : ℝ) : ℂ) * u) ^ (n + 1))⁻¹

def rescaledInnerIntegrand (f : ℂ → ℂ) (α β : ℝ) (n : ℕ) (u : ℂ) : ℂ :=
  u * rescaledValue f α β n u * ((1 + u / n) ^ (n + 1))⁻¹

theorem norm_one_sub_rescaled (n : ℕ) (w : ℂ) :
    ‖1 - (1 + w / n)‖ = ‖w‖ / (n : ℝ) := by
  have he : (1 : ℂ) - (1 + w / n) = -w / n := by ring
  rw [he, norm_div, norm_neg, Complex.norm_natCast]

theorem norm_rescaledValue_le {f : ℂ → ℂ} {α β C : ℝ} {n : ℕ} {w : ℂ}
    (hn : 1 < n) (hC : 0 ≤ C) (hw : 1 ≤ ‖w‖)
    (hsmall : ‖w‖ / (n : ℝ) ≤ Real.exp (-1))
    (hbound : ‖f (1 + w / n)‖ ≤ C * ‖singularModel α β (1 + w / n)‖) :
    ‖rescaledValue f α β n w‖ ≤
      C * (1 + Real.pi) ^ |β| * ‖w‖ ^ (|α| + |β|) := by
  have hn' : 1 < (n : ℝ) := by exact_mod_cast hn
  have hn0 : 0 < (n : ℝ) := lt_trans zero_lt_one hn'
  have hs := singularityScale_pos α β hn'
  have hz : 0 < ‖1 - (1 + w / n)‖ := by
    rw [norm_one_sub_rescaled]
    exact div_pos (lt_of_lt_of_le zero_lt_one hw) hn0
  have hNz : 1 ≤ (n : ℝ) * ‖1 - (1 + w / n)‖ := by
    rw [norm_one_sub_rescaled, mul_div_cancel₀ _ hn0.ne']
    exact hw
  have hz' : ‖1 - (1 + w / n)‖ ≤ Real.exp (-1) := by
    simpa only [norm_one_sub_rescaled] using hsmall
  have hm := normalized_model_bound α β hn0 hz hNz hz'
  rw [norm_one_sub_rescaled, mul_div_cancel₀ _ hn0.ne'] at hm
  rw [rescaledValue, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]
  calc
    _ ≤ C * ‖singularModel α β (1 + w / n)‖ / singularityScale α β n :=
      div_le_div_of_nonneg_right hbound hs.le
    _ = C * (‖singularModel α β (1 + w / n)‖ / singularityScale α β n) := by ring
    _ ≤ C * ((1 + Real.pi) ^ |β| * ‖w‖ ^ (|α| + |β|)) :=
      mul_le_mul_of_nonneg_left hm hC
    _ = _ := by ring

theorem norm_rescaledRayIntegrand_le {f : ℂ → ℂ} {α β C c t : ℝ} {n : ℕ} {u : ℂ}
    (hn : 1 < n) (hC : 0 ≤ C) (hc : 0 < c) (hc' : c ≤ 1) (hu : c ≤ u.re)
    (hu' : ‖u‖ = 1) (ht : 1 ≤ t) (htn : t ≤ n)
    (hsmall : t / (n : ℝ) ≤ Real.exp (-1))
    (hbound : ‖f (1 + ((t : ℂ) * u) / n)‖ ≤
      C * ‖singularModel α β (1 + ((t : ℂ) * u) / n)‖) :
    ‖rescaledRayIntegrand f α β n u t‖ ≤
      (C * (1 + Real.pi) ^ |β|) *
        (t ^ (|α| + |β|) * Real.exp (-c * t / 2)) := by
  have ht0 : 0 ≤ t := le_trans zero_le_one ht
  have hnorm : ‖(t : ℂ) * u‖ = t := by simp [norm_mul, hu', abs_of_nonneg ht0]
  have hv := norm_rescaledValue_le hn hC (hnorm.symm ▸ ht) (hnorm.symm ▸ hsmall) hbound
  rw [hnorm] at hv
  have hk := hankel_scaled_ray_kernel_bound (Nat.zero_lt_of_lt hn) hc hc' hu ht0 htn
  rw [rescaledRayIntegrand, norm_mul, norm_mul, hu', one_mul]
  calc
    _ ≤ (C * (1 + Real.pi) ^ |β| * t ^ (|α| + |β|)) * Real.exp (-c * t / 2) :=
      mul_le_mul hv hk (norm_nonneg _) (by positivity)
    _ = _ := by ring

theorem norm_rescaledInnerIntegrand_le {f : ℂ → ℂ} {α β C : ℝ} {n : ℕ} {u : ℂ}
    (hn : 2 ≤ n) (hC : 0 ≤ C) (hu : ‖u‖ = 1)
    (hsmall : 1 / (n : ℝ) ≤ Real.exp (-1))
    (hbound : ‖f (1 + u / n)‖ ≤ C * ‖singularModel α β (1 + u / n)‖) :
    ‖rescaledInnerIntegrand f α β n u‖ ≤ C * (1 + Real.pi) ^ |β| * Real.exp 4 := by
  have hv := norm_rescaledValue_le (show 1 < n by omega) hC (by rw [hu])
    (by simpa only [hu] using hsmall) hbound
  rw [hu, Real.one_rpow, mul_one] at hv
  have hk := hankel_inner_kernel_bound hn
    (show ‖u / (n : ℂ)‖ ≤ 1 / (n : ℝ) by simp only [norm_div, Complex.norm_natCast, hu, le_refl])
  rw [rescaledInnerIntegrand, norm_mul, norm_mul, hu, one_mul]
  exact mul_le_mul hv hk (norm_nonneg _) (by positivity)

end CriticalFK.F02
