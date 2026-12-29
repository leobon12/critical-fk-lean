import CriticalFK.P603Slab
import MoT.S03A12

/-! P603, the mark: the pinned field of the half-plane with the insertion of an area mark `w`, seen in the chart `rootH w`, is a free field of the disk with three
insertions; the weight of the rooted formula becomes `|w|⁻² |1-y|^(-γ²/2)`, `y` the image of ∞. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Real
namespace CriticalFK.P603
open MoT MoT.Anc MoT.S03F1 MoT.S03F3 MoT.S03A5 CriticalFK.S49

variable {γ : ℝ} {w : ℂ}

/-- The point which `rootH w` sends to ∞. -/
def yw (w : ℂ) : ℂ := star w / w
/-- Three insertions: at the mark 0 and at the points 1 and `y` of the circle. -/
def ins3 (γ : ℝ) (y z : ℂ) : ℝ := -γ * Real.log ‖z‖ - γ * Real.log ‖z - 1‖ - γ * Real.log ‖z - y‖

/-- The continuous part of the pinned kernel. -/
def gq (z w : ℂ) : ℝ := -Real.log ‖z - star w‖ + S24N8A.gp z w

theorem ker_gq : bulkKer gq = pinKer kerH semi := by
  rw [← S24N8A.ker_gp]
  funext z w; unfold bulkKer gq edgeKer kerH; ring

theorem sub_star_ne {z w : ℂ} (hz : 0 < z.im) (hw : 0 < w.im) : z - star w ≠ 0 := fun h => by
  have := congrArg Complex.im h
  simp at this; linarith

theorem cont_gq : Cont2 gq (points hWin) := by
  have h := Real.continuous_posLog
  unfold Cont2 gq S24N8A.gp
  refine ContinuousOn.add (ContinuousOn.log (Continuous.continuousOn (by fun_prop)) fun p hp => ?_).neg (Continuous.continuousOn (by fun_prop))
  exact norm_ne_zero_iff.2 (sub_star_ne hp.1 hp.2)

theorem symm_gq (z w : ℂ) : gq z w = gq w z := by
  have h : ‖z - star w‖ = ‖w - star z‖ := by
    rw [← norm_star (z - star w), star_sub, star_star, norm_sub_rev]
  unfold gq S24N8A.gp; rw [h, add_comm (Real.posLog ‖z‖)]

theorem norm_den (hw : 0 < w.im) (z : ℂ) : ‖den w z‖ = ‖w‖ * ‖z - yw w‖ := by
  rw [← norm_mul, ← norm_neg]
  congr 1
  unfold den yw
  field_simp [w_ne hw]; ring

theorem norm_one_yw (hw : 0 < w.im) : 2 * w.im = ‖w‖ * ‖1 - yw w‖ := by
  rw [← norm_w_sub hw, ← norm_mul]
  congr 1
  unfold yw
  field_simp [w_ne hw]

theorem abs_posLog (r : ℝ) : |Real.log r| = 2 * Real.posLog r - Real.log r := by
  have h := S24N8A.two_max (Real.log r)
  rw [Real.posLog, max_comm, h]; ring

/-- The deterministic part in the chart. -/
theorem mark_fun (hw : 0 < w.im) (h1 : 1 ≤ ‖w‖) (u : ℝ) {z : ℂ} (hz : z ∈ points pWin) (hz1 : z ≠ yw w) :
    S24N8A.mu γ (Q γ - γ) u (rootH w z) + γ * bulkKer gq (rootH w z) w + Q γ * Real.log ‖deriv (rootH w) z‖ =
      (γ - (Q γ - γ)) * pw w z + ins3 γ (yw w) z + (u + γ * Real.log ‖w‖) := by
  have hz' := mem_p.1 hz
  have dz := den_ne hw hz'.2
  have d0 : den w 0 ≠ 0 := den_ne hw (by simp)
  have a := norm_pos_iff.2 dz; have c := norm_pos_iff.2 (w_ne hw)
  have n1 : 0 < ‖1 - z‖ := norm_pos_iff.2 fun h => by
    rw [← sub_eq_zero.1 h, norm_one] at hz'; exact lt_irrefl _ hz'.2
  have nd0 : ‖den w 0‖ = ‖w‖ := by simp [den]
  have r0 : rootH w 0 = w := S49.rootH_zero (w_ne hw)
  have e1 : Real.log ‖rootH w z‖ = 2 * Real.log ‖w‖ + Real.log ‖1 - z‖ - Real.log ‖den w z‖ := by
    rw [rootH_eq, norm_div, norm_mul, norm_ww, Real.log_div (by positivity) a.ne', Real.log_mul (by positivity) n1.ne', Real.log_pow]
    push_cast; ring
  have e2 : Real.log ‖rootH w z - w‖ = Real.log ‖w‖ + Real.log (2 * w.im) + Real.log ‖z‖ - Real.log ‖den w z‖ := by
    have h := norm_rootH_sub hw dz d0
    rw [r0, sub_zero, nd0] at h
    rw [h, Real.log_div (by have := hz'.1; positivity) (by positivity), Real.log_mul (by positivity) hz'.1.ne', Real.log_mul (by positivity) (by positivity),
      Real.log_mul a.ne' c.ne', Real.log_pow]
    push_cast; ring
  have e3 : Real.log ‖rootH w z - star w‖ = Real.log ‖w‖ + Real.log (2 * w.im) - Real.log ‖den w z‖ := by
    have h := norm_rootH_sub_star hw dz d0
    rw [r0, star_zero, mul_zero, sub_zero, norm_one, mul_one, nd0] at h
    rw [h, Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_mul a.ne' c.ne', Real.log_pow]
    push_cast; ring
  have e4 : Real.log ‖deriv (rootH w) z‖ = 2 * Real.log ‖w‖ + Real.log (2 * w.im) - 2 * Real.log ‖den w z‖ := by
    rw [norm_deriv hw dz, Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    push_cast; ring
  have e5 : Real.log ‖den w z‖ = Real.log ‖w‖ + Real.log ‖z - yw w‖ := by
    rw [norm_den hw, Real.log_mul c.ne' (norm_ne_zero_iff.2 (sub_ne_zero.2 hz1))]
  have e6 : Real.posLog ‖w‖ = Real.log ‖w‖ := by rw [Real.posLog, max_eq_right (Real.log_nonneg h1)]
  unfold S24N8A.mu bulkKer gq S24N8A.gp ins3
  rw [pw_eq hw dz, abs_posLog, e2, e3, e4, e6, e1, norm_sub_rev z 1, e5]
  ring

/-- The weight. -/
theorem weight_fun (hγ : γ ≠ 0) (hw : 0 < w.im) (h1 : 1 ≤ ‖w‖) (u : ℝ) :
    -((Q γ - γ) * u) + (γ * S24N8A.mu γ (Q γ - γ) u w + γ ^ 2 * gq w w / 2) - (γ - (Q γ - γ)) * (u + γ * Real.log ‖w‖) =
      -2 * Real.log ‖w‖ - γ ^ 2 / 2 * Real.log ‖1 - yw w‖ := by
  have c := norm_pos_iff.2 (w_ne hw)
  have n1 : 0 < ‖1 - yw w‖ := by
    have := norm_one_yw hw
    by_contra h
    have h2 : ‖1 - yw w‖ = 0 := le_antisymm (not_lt.1 h) (norm_nonneg _)
    rw [h2, mul_zero] at this; linarith
  have e6 : Real.posLog ‖w‖ = Real.log ‖w‖ := by rw [Real.posLog, max_eq_right (Real.log_nonneg h1)]
  have e7 : Real.log ‖w - star w‖ = Real.log ‖w‖ + Real.log ‖1 - yw w‖ := by
    rw [norm_w_sub hw, norm_one_yw hw, Real.log_mul c.ne' n1.ne']
  have hQ : Q γ * γ = 2 + γ ^ 2 / 2 := by
    unfold Q QuantumZipper.Qc; field_simp
  unfold S24N8A.mu gq S24N8A.gp
  rw [e6, e7, abs_of_nonneg (Real.log_nonneg h1)]
  linear_combination (-Real.log ‖w‖) * hQ

end CriticalFK.P603
