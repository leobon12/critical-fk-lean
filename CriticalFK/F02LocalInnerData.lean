import CriticalFK.F02ContourGeometry
import CriticalFK.F02RescaledValues

/-! Local norm and continuity estimates on the circular indentation. -/

noncomputable section

open Complex Set
open scoped Interval

namespace CriticalFK.F02

theorem scaled_inner_point_eq (n : ℕ) (t : ℝ) :
    1 + exp ((t : ℂ) * I) / n = 1 + polarPoint (1 / n) t := by
  simp only [polarPoint, ofReal_div, ofReal_one, ofReal_natCast]
  ring

theorem scaled_inner_point_mem {R θ a ψ t : ℝ} {n : ℕ}
    (hθ : 0 < θ) (hψ : θ < ψ) (hψ' : ψ < Real.pi / 2)
    (houter : ‖1 + polarPoint a ψ‖ < R) (hn : 1 < n) (hna : 1 / (n : ℝ) ≤ a)
    (ht : t ∈ uIcc ψ (2 * Real.pi - ψ)) :
    1 + exp ((t : ℂ) * I) / n ∈ deltaDomain R θ ∩ slitPlane := by
  have hn' : 1 < (n : ℝ) := by exact_mod_cast hn
  have hn0 : 0 < (n : ℝ) := lt_trans zero_lt_one hn'
  rw [uIcc_of_le (show ψ ≤ 2 * Real.pi - ψ by linarith [Real.pi_pos])] at ht
  rw [scaled_inner_point_eq]
  exact ⟨one_add_polarPoint_mem_deltaDomain hθ hψ hψ' (one_div_pos.mpr hn0) hna houter ht,
    one_add_small_polarPoint_mem_slitPlane (by positivity)
      ((div_lt_one hn0).mpr hn') t⟩

theorem local_rescaled_inner_bound {f : ℂ → ℂ} {R θ α β a ψ C : ℝ}
    (hθ : 0 < θ) (hψ : θ < ψ) (hψ' : ψ < Real.pi / 2)
    (ha : a ≤ Real.exp (-1)) (hC : 0 ≤ C)
    (houter : ‖1 + polarPoint a ψ‖ < R)
    (hf : ∀ z ∈ deltaDomain R θ, ‖1 - z‖ ≤ a → ‖f z‖ ≤ C * ‖singularModel α β z‖)
    {n : ℕ} (hn : 2 ≤ n) (hna : 1 / (n : ℝ) ≤ a) {t : ℝ}
    (ht : t ∈ uIcc ψ (2 * Real.pi - ψ)) :
    ‖rescaledInnerIntegrand f α β n (exp ((t : ℂ) * I))‖ ≤
      C * (1 + Real.pi) ^ |β| * Real.exp 4 := by
  apply norm_rescaledInnerIntegrand_le hn hC (norm_exp_ofReal_mul_I t) (hna.trans ha)
  apply hf _ (scaled_inner_point_mem hθ hψ hψ' houter (by omega) hna ht).1
  simpa only [norm_one_sub_rescaled, norm_exp_ofReal_mul_I] using hna

theorem rescaled_inner_continuousOn {f : ℂ → ℂ} {R θ α β a ψ : ℝ}
    (hθ : 0 < θ) (hψ : θ < ψ) (hψ' : ψ < Real.pi / 2)
    (houter : ‖1 + polarPoint a ψ‖ < R)
    (hf : DifferentiableOn ℂ f (deltaDomain R θ)) {n : ℕ} (hn : 1 < n)
    (hna : 1 / (n : ℝ) ≤ a) :
    ContinuousOn (fun t : ℝ => rescaledInnerIntegrand f α β n (exp ((t : ℂ) * I)))
      (uIcc ψ (2 * Real.pi - ψ)) := by
  have hm : MapsTo (fun t : ℝ => 1 + exp ((t : ℂ) * I) / n)
      (uIcc ψ (2 * Real.pi - ψ)) (deltaDomain R θ ∩ slitPlane) := by
    intro t ht
    exact scaled_inner_point_mem hθ hψ hψ' houter hn hna ht
  have hc : ContinuousOn (fun t : ℝ => f (1 + exp ((t : ℂ) * I) / n))
      (uIcc ψ (2 * Real.pi - ψ)) :=
    hf.continuousOn.comp (by fun_prop) (fun t ht => (hm ht).1)
  have hk : ContinuousOn (fun t : ℝ => ((1 + exp ((t : ℂ) * I) / n) ^ (n + 1))⁻¹)
      (uIcc ψ (2 * Real.pi - ψ)) := by
    apply ContinuousOn.inv₀ (by fun_prop)
    intro t ht
    exact pow_ne_zero _ (slitPlane_ne_zero (hm ht).2)
  exact ((show ContinuousOn (fun t : ℝ => exp ((t : ℂ) * I)) _ by fun_prop).mul
    (hc.div_const _)).mul hk

end CriticalFK.F02
