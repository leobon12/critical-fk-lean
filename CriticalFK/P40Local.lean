import CriticalFK.S01StatementsLocal
import Mathlib.Topology.Compactness.Lindelof

noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open scoped Classical

namespace CriticalFK.P40

/-- A countable subcover retains each patch's own pin and measurable reading. -/
theorem D2_1_of : CriticalFK.S01.D2_1 := by
  intro U P
  constructor
  · rintro ⟨V, ρ, hcover, h⟩ x hx
    rw [hcover] at hx
    obtain ⟨n, hn⟩ := mem_iUnion.mp hx
    exact ⟨V n, ρ n, hn, h n ⟨x, hn⟩⟩
  · intro h
    by_cases hU : (points U).Nonempty
    · letI : Nonempty (points U) := hU.to_subtype
      choose V ρ hx hAC hm using fun x : points U => h x x.2
      obtain ⟨f, hf⟩ := (HereditarilyLindelofSpace.isLindelof (points U)).indexed_countable_subcover
        (fun x => points (V x)) (fun x => (V x).isOpen)
        (fun x hxU => mem_iUnion.mpr ⟨⟨x, hxU⟩, hx ⟨x, hxU⟩⟩)
      refine ⟨fun n => V (f n), fun n => ρ (f n), subset_antisymm hf ?_, ?_⟩
      · exact iUnion_subset fun n => (hAC (f n)).1
      · intro n _
        exact ⟨hAC (f n), hm (f n)⟩
    · refine ⟨fun _ => ⊥, fun _ => 0, ?_, ?_⟩
      · simpa only [points, TopologicalSpace.Opens.coe_bot, iUnion_empty] using
          not_nonempty_iff_eq_empty.mp hU
      · intro n hn
        exact False.elim (by simpa [points] using hn)

end CriticalFK.P40
