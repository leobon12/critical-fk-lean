import CriticalFK.S09DefsPlacements
import Mathlib.Data.Set.Card

noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal Classical
namespace CriticalFK.S09

def qualifyingLoops (μ : Measure ST3.Sphere) (Γ : ST3.LoopCollection)
    (length : ST3.Loop → ℝ) (a b δ : ℝ) : Set (ST3.Occurrence Γ) :=
  {i | a ≤ length (ST3.occurrenceLoop i) ∧ length (ST3.occurrenceLoop i) ≤ b ∧
    ENNReal.ofReal δ < μ (S08.sideDomain (ST3.occurrenceLoop i) false) ∧
    ENNReal.ofReal δ < μ (S08.sideDomain (ST3.occurrenceLoop i) true)}

def qualifyingCount (μ : Measure ST3.Sphere) (Γ : ST3.LoopCollection)
    (length : ST3.Loop → ℝ) (a b δ : ℝ) : ℕ :=
  (qualifyingLoops μ Γ length a b δ).ncard

/-- Lengths travel in the very same multiplicity-preserving matching as
the full tours. Length is only required on the finitely retained pairs. -/
def LengthMatching (Γ : ℕ → ST3.LoopCollection) (Δ : ST3.LoopCollection)
    (l : ℕ → ST3.Loop → ℝ) (k : ST3.Loop → ℝ) : Prop :=
  ∀ ε > 0, ∀ᶠ n in atTop, ∃ M : ST3.PartialMatching (Γ n) Δ,
    M.HasTolerance ε ∧ ∀ i : M.source,
      |l n (ST3.occurrenceLoop i.val) - k (ST3.occurrenceLoop (M.equiv i).val)| < ε

example (μ : Measure ST3.Sphere) (l : ST3.Loop → ℝ) (a b δ : ℝ) :
    qualifyingCount μ ST3.emptyCollection l a b δ = 0 := by
  have he : qualifyingLoops μ ST3.emptyCollection l a b δ = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro i hi
    have h := i.property
    simp [ST3.emptyCollection] at h
  simp [qualifyingCount, he]

end CriticalFK.S09
