import CriticalFK.P724Outer
import CriticalFK.P724Match

/-! P724, part 5: the bad pairs (field, loops). -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal Classical
namespace CriticalFK.P724
open S49 ST3

/-- There is a loop with property `T` around 0 whose two lengths do not agree. -/
def Bad (W : Window) (A : Set Sph) : Set (Fld W × LoopCollection) := {x | ∃ i : Occurrence x.2,
  (occurrenceLoop i).IsSimple ∧ (occurrenceLoop i).trace ⊆ A ∧ S08.surroundsZero (occurrenceLoop i) ∧
    ¬ Match x.1 (occurrenceLoop i)}

theorem Bad.mono {W : Window} {A B : Set Sph} (h : A ⊆ B) : Bad W A ⊆ Bad W B :=
  fun _ ⟨i, a, b, c⟩ => ⟨i, a, b.trans h, c⟩

/-- The trace of a loop around 0 in a set of finite points of `W ∪ {0}`. -/
theorem trace_in {W : Window} {A : Set Sph} (hA : A ⊆ pt '' (points W ∪ {0})) {L : Loop} (h0 : S08.surroundsZero L)
    (hL : L.trace ⊆ A) : flat L.trace ⊆ points W := by
  intro z hz
  obtain ⟨u, hu, e⟩ := hA (hL hz)
  rw [OnePoint.coe_injective e] at hu
  rcases hu with hu | hu
  · exact hu
  · exact absurd (by rw [← mem_singleton_iff.1 hu]; exact hz) (P626.zero_not_trace h0)

theorem bad_stable {W : Window} {A : Set Sph} (hA : A ⊆ pt '' (points W ∪ {0})) : Stable (Bad W A) := by
  intro h Γ w hw
  refine exists_congr fun i => and_congr_right fun _ => and_congr_right fun h2 => and_congr_right fun h3 => not_congr ?_
  exact Match.add_iff (trace_in hA h3 h2) hw

end CriticalFK.P724
