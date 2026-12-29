import CriticalFK.F02ContourGeometry
import CriticalFK.F02LogBranches
import CriticalFK.F02RescaledValues

/-! The local bound for `f` applies throughout each shrinking ray. The
regularity needed for interval integrals follows from holomorphy. -/

noncomputable section

open Complex Set
open scoped Interval

namespace CriticalFK.F02

theorem scaled_ray_point_eq (n : ℕ) (t ψ : ℝ) :
    1 + (t : ℂ) * exp ((ψ : ℂ) * I) / n = 1 + polarPoint (t / n) ψ := by
  simp only [polarPoint, ofReal_div, ofReal_natCast]
  ring

theorem ray_point_mem {R θ a ψ φ r : ℝ}
    (hθ : 0 < θ) (hψ : θ < ψ) (hψ' : ψ < Real.pi / 2)
    (houter : ‖1 + polarPoint a ψ‖ < R)
    (hφ : φ = ψ ∨ φ = 2 * Real.pi - ψ) (hr : 0 < r) (hra : r ≤ a) :
    1 + polarPoint r φ ∈ deltaDomain R θ ∩ slitPlane := by
  have hφ' : φ ∈ Icc ψ (2 * Real.pi - ψ) := by
    rcases hφ with rfl | rfl <;> constructor <;> linarith [Real.pi_pos]
  exact ⟨one_add_polarPoint_mem_deltaDomain hθ hψ hψ' hr hra houter hφ',
    one_add_ray_mem_slitPlane hr.le (hθ.trans hψ) hψ' hφ⟩

theorem ray_kernel_continuous_radius {f : ℂ → ℂ} {R θ a ρ ψ φ : ℝ}
    (hθ : 0 < θ) (hψ : θ < ψ) (hψ' : ψ < Real.pi / 2)
    (hρ : 0 < ρ) (hρa : ρ ≤ a) (houter : ‖1 + polarPoint a ψ‖ < R)
    (hφ : φ = ψ ∨ φ = 2 * Real.pi - ψ)
    (hf : DifferentiableOn ℂ f (deltaDomain R θ)) (n : ℕ) :
    ContinuousOn (fun r : ℝ => f (1 + polarPoint r φ) /
      (1 + polarPoint r φ) ^ (n + 1)) (uIcc ρ a) := by
  have hm : MapsTo (fun r => 1 + polarPoint r φ) (uIcc ρ a) (deltaDomain R θ ∩ slitPlane) := by
    intro r hr
    rw [uIcc_of_le hρa] at hr
    exact ray_point_mem hθ hψ hψ' houter hφ (hρ.trans_le hr.1) hr.2
  have hc := continuousOn_coefficient_kernel
    (hf.continuousOn.mono (inter_subset_left (t := slitPlane)))
    (fun z hz => slitPlane_ne_zero hz.2) n
  exact hc.comp (by unfold polarPoint; fun_prop) hm

theorem local_rescaled_ray_bound {f : ℂ → ℂ} {R θ α β a ψ φ C : ℝ}
    (hθ : 0 < θ) (hψ : θ < ψ) (hψ' : ψ < Real.pi / 2)
    (ha : a ≤ Real.exp (-1)) (hC : 0 ≤ C)
    (houter : ‖1 + polarPoint a ψ‖ < R)
    (hφ : φ = ψ ∨ φ = 2 * Real.pi - ψ)
    (hf : ∀ z ∈ deltaDomain R θ, ‖1 - z‖ ≤ a → ‖f z‖ ≤ C * ‖singularModel α β z‖)
    {n : ℕ} (hn : 1 < n) {t : ℝ} (ht : t ∈ Icc 1 ((n : ℝ) * a)) :
    ‖rescaledRayIntegrand f α β n (exp ((φ : ℂ) * I)) t‖ ≤
      (C * (1 + Real.pi) ^ |β|) *
        (t ^ (|α| + |β|) * Real.exp (-Real.cos ψ * t / 2)) := by
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hn)
  have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ht.1
  have hra : t / (n : ℝ) ≤ a := (div_le_iff₀ hn0).mpr (by linarith [ht.2])
  have hapt : a < 1 := ha.trans_lt (Real.exp_lt_one_iff.mpr (by norm_num))
  have hcos : 0 < Real.cos ψ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hψ'⟩
  have hφcos : Real.cos φ = Real.cos ψ := by
    rcases hφ with rfl | rfl <;> simp
  have hp := ray_point_mem hθ hψ hψ' houter hφ (div_pos ht0 hn0) hra
  apply norm_rescaledRayIntegrand_le hn hC hcos (Real.cos_le_one ψ)
    (by simp only [exp_ofReal_mul_I_re, hφcos, le_refl]) (norm_exp_ofReal_mul_I φ)
    ht.1 (by nlinarith [ht.2]) (hra.trans ha)
  rw [scaled_ray_point_eq]
  apply hf _ hp.1
  have he : 1 - (1 + polarPoint (t / (n : ℝ)) φ) = -polarPoint (t / n) φ := by ring
  rw [he, norm_neg, norm_polarPoint (div_nonneg ht0.le hn0.le)]
  exact hra

theorem rescaled_ray_continuousOn {f : ℂ → ℂ} {R θ α β a ψ φ : ℝ}
    (hθ : 0 < θ) (hψ : θ < ψ) (hψ' : ψ < Real.pi / 2)
    (houter : ‖1 + polarPoint a ψ‖ < R) (hφ : φ = ψ ∨ φ = 2 * Real.pi - ψ)
    (hf : DifferentiableOn ℂ f (deltaDomain R θ)) {n : ℕ} (hn : 0 < n)
    (hna : 1 / (n : ℝ) ≤ a) :
    ContinuousOn (rescaledRayIntegrand f α β n (exp ((φ : ℂ) * I)))
      (Icc 1 ((n : ℝ) * a)) := by
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast hn
  have hm : MapsTo (fun t : ℝ => 1 + (t : ℂ) * exp ((φ : ℂ) * I) / n)
      (Icc 1 ((n : ℝ) * a)) (deltaDomain R θ ∩ slitPlane) := by
    intro t ht
    dsimp only
    rw [scaled_ray_point_eq]
    exact ray_point_mem hθ hψ hψ' houter hφ
      (div_pos (lt_of_lt_of_le zero_lt_one ht.1) hn0)
      ((div_le_iff₀ hn0).mpr (by linarith [ht.2]))
  have hc : ContinuousOn (fun t : ℝ => f (1 + (t : ℂ) * exp ((φ : ℂ) * I) / n))
      (Icc 1 ((n : ℝ) * a)) :=
    hf.continuousOn.comp (by fun_prop) (fun t ht => (hm ht).1)
  have hk : ContinuousOn (fun t : ℝ => ((1 + ((t / n : ℝ) : ℂ) *
      exp ((φ : ℂ) * I)) ^ (n + 1))⁻¹) (Icc 1 ((n : ℝ) * a)) := by
    apply ContinuousOn.inv₀ (by fun_prop)
    intro t ht
    apply pow_ne_zero
    have hh := slitPlane_ne_zero (hm ht).2
    convert! hh using 1
    push_cast
    ring
  exact (continuousOn_const.mul (hc.div_const _)).mul hk

end CriticalFK.F02
