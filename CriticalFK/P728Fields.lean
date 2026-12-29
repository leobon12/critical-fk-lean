import CriticalFK.P467NodeB
import CriticalFK.P467First
import CriticalFK.P469Gauge

/-! P728: one invariant Borel set of quantum fields, and the sides of the trunk, for almost every pair. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical

namespace CriticalFK.P728
open S41 S44 P469

/-! ## Invariant sets of quantum fields -/

/-- One invariant Borel set with all regularity of the quantum field. -/
theorem exists_field_set : ∃ G : Set HField, MeasurableSet G ∧
    (∀ h ∈ G, (P282.Dil 2 h ∧ P282.Mass 2 h) ∧ h ∈ P467.G0 ∧ P291.Fine h) ∧ (∀ᵐ h ∂D2, h ∈ G) ∧
    ∀ a : ℝ, 0 < a → ∀ h, chg 2 hWin (mulChart a) h ∈ G ↔ h ∈ G := by
  obtain ⟨A, a1, a2, a3, a4⟩ := exists_gauge_set
  obtain ⟨B, b1, b2, b3, b4, -⟩ := P291.exists_fine 2
  refine ⟨A ∩ (P467.G0 ∩ B), a1.inter (P467.meas_G0.inter b1), fun h hh => ⟨a2 h hh.1, hh.2.1, b2 h hh.2.2⟩, ?_, ?_⟩
  · filter_upwards [a3, P467.ae_G2, b3] with h h1 h2 h3 using ⟨h1, h2, h3⟩
  · intro a ha h
    exact and_congr (a4 a ha h) (and_congr (P467.dl_G0 ha) (b4 a ha h))

theorem ae_sides : ∀ᵐ x ∂duoLaw, ∀ s, Cut.side 2 s (x.1, line x.2) ∈ P291.allIn P467.G0 := by
  filter_upwards [P467.root_ok P467.c1_holds .left] with x hx s
  have h := (hx.side s).1
  simpa [nodeLine] using h

end CriticalFK.P728
#print axioms CriticalFK.P728.exists_field_set
#print axioms CriticalFK.P728.ae_sides
