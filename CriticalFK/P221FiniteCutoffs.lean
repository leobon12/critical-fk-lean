import CriticalFK.P221DepthPatterns
import Mathlib.Data.Finset.Lattice.Fold

/-! The finite-representative maximum in the proof of P6.11, p. 101.
The property being transferred must depend on the common history itself.
Individual sample cutoffs alone do not imply this conclusion. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P221

theorem uniform_cutoff_of_finite_histories {T A : Type*} (history : T → A)
    (hf : (range history).Finite) (P : A → ℕ → Prop)
    (hP : ∀ t, ∃ N, ∀ n ≥ N, P (history t) n) :
    ∃ N, ∀ t n, N ≤ n → P (history t) n := by
  obtain ⟨reps, hreps⟩ := finite_range_representatives history hf
  choose cutoff hcutoff using hP
  refine ⟨reps.sup cutoff, ?_⟩
  intro t n hn
  obtain ⟨u, hu, he⟩ := hreps t
  rw [he]
  exact hcutoff u n ((Finset.le_sup hu).trans hn)

/-- Finite histories and a bounded set of relative levels give a finite
set of exact readouts jointly over all samples and those levels. -/
theorem finite_values_of_finite_histories {T I A : Type*} (history : T → I → A)
    (hf : (range history).Finite) (levels : Set I) (hl : levels.Finite) :
    {a | ∃ t i, i ∈ levels ∧ a = history t i}.Finite := by
  apply ((hf.prod hl).image (fun p : (I → A) × I => p.1 p.2)).subset
  rintro a ⟨t, i, hi, rfl⟩
  exact ⟨(history t, i), ⟨mem_range_self t, hi⟩, rfl⟩

end CriticalFK.P221
