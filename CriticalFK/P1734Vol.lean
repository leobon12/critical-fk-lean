import CriticalFK.P191OneSide
import CriticalFK.P494Inputs
import CriticalFK.P480Halt

/-! P1734: the volume of a critical disk of macroscopic length takes a given value with probability at most C/n. -/
noncomputable section
open Set MeasureTheory Filter
open scoped Classical ENNReal
namespace CriticalFK.P1734
open S03 P480

theorem crit_volume (p v : ℕ) : crit p {F | diskVolume F.2 = v} = criticalDisk p {E : Disk p | (diskVolume E : ℤ) = v} := by
  rw [crit, Measure.map_apply (measurable_of_countable _) .of_discrete]
  congr 1
  ext E
  exact Nat.cast_inj.symm

/-- The constant of a window. -/
def cst (α : ℝ) : ℝ≥0∞ := ENNReal.ofReal (4 * Real.exp (-2) / α ^ 2 + 1)

theorem volume_bound {α β : ℝ} (hα : 0 < α) (hαβ : α < β) : ∀ᶠ n : ℕ in atTop, ∀ p v : ℕ, α ≤ p / B n → p / B n ≤ β → v ≤ 2 * n →
    (n : ℝ≥0∞) * crit p {F | diskVolume F.2 = v} ≤ cst α := by
  filter_upwards [P191.local_bound P494.reservoir_limit hα hαβ] with n hn p v h1 h2 hv
  have h := hn p (2 * n - v) h1 h2
  have e : (2 * (n : ℤ) - ((2 * n - v : ℕ) : ℤ)) = v := by omega
  rw [e] at h
  rw [crit_volume, P191.volume_point, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal h

end CriticalFK.P1734
