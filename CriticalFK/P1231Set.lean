import Mathlib.MeasureTheory.MeasurableSpace.Constructions

/-! P1231: countable quantifiers of events. -/
open Set MeasureTheory
namespace CriticalFK.P1231

theorem forall_event {X : Type*} [MeasurableSpace X] {ι : Sort*} [Countable ι] {p : ι → X → Prop}
    (h : ∀ i, MeasurableSet {x | p i x}) : MeasurableSet {x | ∀ i, p i x} := by
  have : {x | ∀ i, p i x} = ⋂ i, {x | p i x} := by ext x; simp
  rw [this]; exact MeasurableSet.iInter h

theorem exists_event {X : Type*} [MeasurableSpace X] {ι : Sort*} [Countable ι] {p : ι → X → Prop}
    (h : ∀ i, MeasurableSet {x | p i x}) : MeasurableSet {x | ∃ i, p i x} := by
  have : {x | ∃ i, p i x} = ⋃ i, {x | p i x} := by ext x; simp
  rw [this]; exact MeasurableSet.iUnion h

end CriticalFK.P1231
