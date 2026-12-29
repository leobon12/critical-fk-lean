import CriticalFK.S49Statements2

/-! The existential removable class in the revised P614 target can be
chosen to be exactly the class of regular closed traces. Thus its two
probabilistic membership clauses are the remaining obligations. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set

namespace CriticalFK.P614
open ST3 (Occurrence occurrenceLoop)

/-- Exact reduction of the strengthened statement; this is an equivalence,
not a replacement of either of its two almost-sure assertions. -/
theorem loopsRemovable_iff : S49.LoopsRemovable ↔
    (∀ᵐ Γ ∂S49.nest, ∀ i : Occurrence Γ,
      Regular (S49.flat (occurrenceLoop i).trace)) ∧
    (∀ᵐ Γ ∂S49.whole, ∀ i : Occurrence Γ,
      Regular (S49.flat (occurrenceLoop i).trace)) := by
  constructor
  · rintro ⟨C, _, hreg, hn, hw⟩
    exact ⟨hn.mono fun Γ hΓ i => hreg _ (hΓ i),
      hw.mono fun Γ hΓ i => hreg _ (hΓ i)⟩
  · rintro ⟨hn, hw⟩
    exact ⟨{c | Regular c}, regular_pairwise, fun _ hc => hc, hn, hw⟩

end CriticalFK.P614
