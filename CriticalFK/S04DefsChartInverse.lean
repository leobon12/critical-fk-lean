import CriticalFK.S04DefsCharts

noncomputable section
open MeasureTheory Set IGBlueprint MoT
open scoped Classical
namespace CriticalFK.S04

/-- Inverse restricted to the actual source domain. A conformal map need
not be globally injective as a total function ℂ→ℂ. -/
def sourceInverse (V : Window) (f : ℂ → ℂ) (w : ℂ) : ℂ :=
  if h : ∃ z ∈ points V, f z = w then h.choose else 0

theorem sourceInverse_mem {V : Window} {f : ℂ → ℂ} {w : ℂ}
    (h : w ∈ f '' points V) : sourceInverse V f w ∈ points V ∧ f (sourceInverse V f w) = w := by
  have he : ∃ z ∈ points V, f z = w := h
  unfold sourceInverse
  rw [dite_eq_left he]
  exact he.choose_spec

theorem sourceInverse_left {U V : Window} {f : ℂ → ℂ}
    (hf : Conf f V U) {z : ℂ} (hz : z ∈ points V) : sourceInverse V f (f z) = z := by
  have h := sourceInverse_mem (mem_image_of_mem f hz)
  exact hf.inj h.1 hz h.2

end CriticalFK.S04
