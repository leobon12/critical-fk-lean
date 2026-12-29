import CriticalFK.F02RescaledAsymptotics
import CriticalFK.F02PowerLimit

/-! The pure-power coefficient formula normalizes the Hankel functional.
This includes the zeros of the reciprocal Gamma function. -/

noncomputable section
open Complex Filter Asymptotics Set
open scoped Topology
namespace CriticalFK.F02

theorem pure_power_coefficient_limit (α : ℝ) :
    Tendsto (fun n => coefficient (fun z : ℂ => (1-z)^(α : ℂ)) n /
      (coefficientScale α 0 n : ℂ)) atTop (𝓝 ((Real.Gamma (-α) : ℂ)⁻¹)) := by
  have hh := (real_power_coefficient_limit (-α)).ofReal
  simp only [ofReal_inv] at hh
  apply hh.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast hn
  have he : (α : ℂ) = -((-α : ℝ) : ℂ) := by simp
  rw [he, coefficient_real_power]
  simp only [coefficientScale, Real.rpow_zero, mul_one, ofReal_mul]
  rw [div_eq_mul_inv, ← ofReal_inv, ← Real.rpow_neg hn0.le]
  congr 2
  ring

namespace TransferData
variable {f : ℂ → ℂ} {R θ α β : ℝ} (d : TransferData f R θ α β)

def purePowerData (s : ℝ) : TransferData (fun z : ℂ => (1-z)^(s : ℂ)) R θ s 0 where
  hR := d.hR
  hθ := d.hθ
  ψ := d.ψ
  hψ := d.hψ
  hψ' := d.hψ'
  a := d.a
  ha := d.ha
  haSmall := d.haSmall
  C := 1
  hC := zero_le_one
  houter := d.houter
  analytic := by
    intro z hz
    exact (((differentiableAt_const (1 : ℂ)).sub differentiableAt_id).cpow_const
      (one_sub_mem_slitPlane d.hθ hz)).differentiableWithinAt
  bound := by intros; simp [singularModel]

theorem hankel_power_value (s : ℝ) :
    hankelFunctional (fun w : ℂ => (-w)^(s : ℂ)) d.ψ = (Real.Gamma (-s) : ℂ)⁻¹ := by
  have hp : HasRescaledLimit (fun z : ℂ => (1-z)^(s : ℂ)) s 0 d.ψ
      (fun w : ℂ => (-w)^(s : ℂ)) := by
    intro r hr φ hφ
    have hr0 : 0 < r := zero_lt_one.trans_le hr
    have hw : polarPoint r φ ≠ 0 := norm_pos_iff.mp (by rw [norm_polarPoint hr0.le]; exact hr0)
    simpa only [singularModel, ofReal_zero, cpow_zero, mul_one, rescaledValue] using
      singularModel_scaled_limit s 0 hw
  exact tendsto_nhds_unique ((d.purePowerData s).coefficient_normalized_limit hp)
    (pure_power_coefficient_limit s)

end TransferData

theorem coefficient_power_log_limit {f : ℂ → ℂ} {R θ α β : ℝ} {c : ℂ}
    (hR : 1 < R) (hθ : 0 < θ) (hθ' : θ < Real.pi / 2)
    (hf : DifferentiableOn ℂ f (deltaDomain R θ))
    (h : (fun z => f z-c*singularModel α β z) =o[atSingularity R θ] singularModel α β) :
    Tendsto (fun n => coefficient f n / (coefficientScale α β n : ℂ))
      atTop (𝓝 (c/(Real.Gamma (-α) : ℂ))) := by
  have hb : f =O[atSingularity R θ] singularModel α β := by
    convert! h.add_isBigO ((isBigO_refl (singularModel α β) _).const_mul_left c) using 1
    funext z
    ring
  obtain ⟨d⟩ := exists_transferData hR hθ hθ' hf hb
  have hl : HasRescaledLimit f α β d.ψ (fun w => c*(-w)^(α : ℂ)) := by
    intro r hr φ hφ
    have hr0 : 0 < r := zero_lt_one.trans_le hr
    apply power_log_rescaledValue_limit _ (d.scaled_point_tendsto_singularity hr0 hφ) h
    exact norm_pos_iff.mp (by rw [norm_polarPoint hr0.le]; exact hr0)
  have hh := d.coefficient_normalized_limit hl
  rwa [hankelFunctional_const_mul, d.hankel_power_value, ← div_eq_mul_inv] at hh

theorem transfer_power_log {f : ℂ → ℂ} {R θ α β : ℝ} {c : ℂ}
    (hR : 1 < R) (hθ : 0 < θ) (hθ' : θ < Real.pi / 2)
    (hf : DifferentiableOn ℂ f (deltaDomain R θ))
    (h : (fun z => f z - c * singularModel α β z)
      =o[atSingularity R θ] singularModel α β) :
    (fun n => coefficient f n - c * (coefficientScale α β n : ℂ) /
      (Real.Gamma (-α) : ℂ)) =o[atTop] coefficientScale α β := by
  apply isLittleO_of_normalized_limit_zero
  have hh := (coefficient_power_log_limit hR hθ hθ' hf h).sub_const
    (c/(Real.Gamma (-α) : ℂ))
  simp only [sub_self] at hh
  apply hh.congr'
  filter_upwards [coefficientScale_eventually_pos α β] with n hn
  have hs := ofReal_ne_zero.mpr hn.ne'
  rw [sub_div, mul_div_right_comm c, mul_div_cancel_right₀ _ hs]

end CriticalFK.F02
