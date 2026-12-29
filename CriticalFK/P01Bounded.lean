import CriticalFK.P01Perturb

set_option autoImplicit false
noncomputable section
open PositiveQMetric Set
open scoped ENNReal
namespace CriticalFK.P01.Internal
variable {d : ℕ}

/-- Replace the local logarithm by `max 1 log`, and cover any bounded set. -/
theorem LogBound.bounded {M : LSCMetric (Space d)} {θ : ℝ}
    (hb : LogBound M θ) (hθ : 0 < θ) (U : Set (Space d)) (hU : Bornology.IsBounded U) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ U, ∀ y ∈ U, x ≠ y →
      M (x, y) ≤ ENNReal.ofReal (C * (max 1 (Real.log (1 / ‖x - y‖))) ^ (-θ)) := by
  obtain ⟨r, hr⟩ := hU.exists_norm_le
  obtain ⟨R, hR⟩ := exists_nat_ge r
  have hu : ∀ x ∈ U, ‖x‖ ≤ R := fun x hx => (hr x hx).trans hR
  obtain ⟨C₀, hc⟩ := hb R
  obtain ⟨B, hB, hbound⟩ := hb.global_bound hθ R
  refine ⟨max C₀ B, hB.trans_le (le_max_right _ _), fun x hx y hy hxy => ?_⟩
  have h0 : 0 < ‖x - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hxy)
  by_cases hlog : Real.log (1 / ‖x - y‖) ≤ 1
  · rw [max_eq_left hlog, Real.one_rpow, mul_one]
    exact (hbound x y (hu x hx) (hu y hy)).trans (ENNReal.ofReal_le_ofReal (le_max_right _ _))
  · have hlog' : 1 < Real.log (1 / ‖x - y‖) := lt_of_not_ge hlog
    have hsmall : ‖x - y‖ ≤ 1 / 2 := by
      by_contra hn
      have hdiv : 1 / ‖x - y‖ ≤ 2 := (div_le_iff₀ h0).2 (by linarith)
      have hl2 : Real.log 2 ≤ 1 := by
        have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
        linarith
      exact hlog'.not_ge ((Real.log_le_log (by positivity) hdiv).trans hl2)
    rw [max_eq_right hlog'.le]
    exact (hc x y (hu x hx) (hu y hy) h0 hsmall).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (Real.rpow_nonneg (by linarith) _)))

end CriticalFK.P01.Internal
