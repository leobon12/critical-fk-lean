import CriticalFK.F02Scaling
import Mathlib.Analysis.Complex.Asymptotics

/-! Conversion between normalized coefficient limits and O/o notation. -/

noncomputable section

open Complex Filter Asymptotics
open scoped Topology

namespace CriticalFK.F02

theorem coefficientScale_pos (α β : ℝ) {n : ℕ} (hn : 1 < n) :
    0 < coefficientScale α β n := by
  rw [coefficientScale_eq_singularityScale_div α β (Nat.zero_lt_of_lt hn)]
  exact div_pos (singularityScale_pos α β (by exact_mod_cast hn))
    (by exact_mod_cast (Nat.zero_lt_of_lt hn))

theorem coefficientScale_eventually_pos (α β : ℝ) :
    ∀ᶠ n in atTop, 0 < coefficientScale α β n :=
  (eventually_gt_atTop 1).mono (fun n hn => coefficientScale_pos α β hn)

theorem isBigO_of_normalized_bound {u : ℕ → ℂ} {α β M : ℝ}
    (h : ∀ᶠ n in atTop, ‖u n / (coefficientScale α β n : ℂ)‖ ≤ M) :
    u =O[atTop] coefficientScale α β := by
  apply IsBigO.of_bound M
  filter_upwards [h, coefficientScale_eventually_pos α β] with n hn hp
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp] at hn
  rw [Real.norm_eq_abs, abs_of_pos hp]
  exact (div_le_iff₀ hp).mp hn

theorem isLittleO_of_normalized_limit_zero {u : ℕ → ℂ} {α β : ℝ}
    (h : Tendsto (fun n => u n / (coefficientScale α β n : ℂ)) atTop (𝓝 0)) :
    u =o[atTop] coefficientScale α β := by
  apply Complex.isLittleO_ofReal_right.mp
  apply (isLittleO_iff_tendsto' _).mpr h
  filter_upwards [coefficientScale_eventually_pos α β] with n hn
  intro he
  exact False.elim ((ofReal_ne_zero.mpr hn.ne') he)

end CriticalFK.F02
