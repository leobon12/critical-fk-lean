import CriticalFK.P170Span
import CriticalFK.P494Kernel
import CriticalFK.S08StatementsPalm

/-! Joint measurability of the total area-kernel choice and its critical
disintegration property. The final assembly is in P663Measurable. -/
noncomputable section
open MeasureTheory Set
namespace CriticalFK.P663
open S08

/-- The total choice is jointly measurable even when it falls back to zero. -/
lemma measurable_diskAreaKernel (γ : ℝ) :
    Measurable (Function.uncurry (diskAreaKernel γ)) := by
  rcases P170.kernel_cases γ with h | h
  · exact h.1
  · rw [h]
    exact measurable_const

lemma critical_disintegration (s : ℝ) (hs : 0 < s) :
    IsAreaDisintegration (S04.criticalDisk s) diskArea
      (S04.diskAreaLaw 1 s) (diskAreaKernel 2 s) := by
  simpa only [P189.shape_two, S04.criticalDisk] using P494.chosen_kernel.2 s hs

#print axioms measurable_diskAreaKernel
#print axioms critical_disintegration
end CriticalFK.P663
