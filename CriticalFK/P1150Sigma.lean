import Mathlib.MeasureTheory.MeasurableSpace.CountablyGenerated

/-! A set measurable for a join uses only countably many sets of the left
sigma-algebra. -/
set_option autoImplicit false
open Set MeasureTheory
namespace CriticalFK.P1150

theorem exists_countable_left {Ω : Type*} {A B : MeasurableSpace Ω} {s : Set Ω}
    (hs : MeasurableSet[A ⊔ B] s) :
    ∃ t : Set (Set Ω), t.Countable ∧ (∀ u ∈ t, MeasurableSet[A] u) ∧
      MeasurableSet[MeasurableSpace.generateFrom t ⊔ B] s := by
  replace hs := MeasurableSpace.measurableSet_sup.1 hs
  induction hs with
  | basic u hu =>
    rcases hu with hu | hu
    · exact ⟨{u}, countable_singleton u, by rintro _ rfl; exact hu,
        le_sup_left (a := MeasurableSpace.generateFrom {u}) (b := B) _
          (MeasurableSpace.measurableSet_generateFrom rfl)⟩
    · exact ⟨∅, countable_empty, fun _ h => h.elim, le_sup_right (b := B) _ hu⟩
  | empty => exact ⟨∅, countable_empty, fun _ h => h.elim,
      @MeasurableSet.empty Ω (MeasurableSpace.generateFrom ∅ ⊔ B)⟩
  | compl u _ ih =>
    obtain ⟨t, h1, h2, h3⟩ := ih
    exact ⟨t, h1, h2, h3.compl⟩
  | iUnion f _ ih =>
    choose t h1 h2 h3 using ih
    refine ⟨⋃ n, t n, countable_iUnion h1, fun u hu => ?_, ?_⟩
    · obtain ⟨n, hn⟩ := mem_iUnion.1 hu
      exact h2 n u hn
    · refine MeasurableSet.iUnion fun n => ?_
      exact sup_le_sup_right (MeasurableSpace.generateFrom_mono (subset_iUnion t n)) B _ (h3 n)

/-- Countably many random variables, each measurable for `A ⊔ B n`, need
only one countably generated part of `A`. -/
theorem exists_countable_part {Ω : Type*} {ι : Type*} [Countable ι] {A : MeasurableSpace Ω}
    {B : ι → MeasurableSpace Ω} {Y : ι → Type*} [∀ i, MeasurableSpace (Y i)]
    [∀ i, MeasurableSpace.CountablyGenerated (Y i)] {f : ∀ i, Ω → Y i}
    (hf : ∀ i, Measurable[A ⊔ B i] (f i)) :
    ∃ A₀ : MeasurableSpace Ω, @MeasurableSpace.CountablyGenerated Ω A₀ ∧ A₀ ≤ A ∧
      ∀ i, Measurable[A₀ ⊔ B i] (f i) := by
  have hc : ∀ (i : ι) (n : ℕ), ∃ t : Set (Set Ω), t.Countable ∧ (∀ u ∈ t, MeasurableSet[A] u) ∧
      MeasurableSet[MeasurableSpace.generateFrom t ⊔ B i]
        (f i ⁻¹' MeasurableSpace.natGeneratingSequence (Y i) n) := fun i n =>
    exists_countable_left (hf i (MeasurableSpace.measurableSet_natGeneratingSequence n))
  choose t h1 h2 h3 using hc
  refine ⟨MeasurableSpace.generateFrom (⋃ i, ⋃ n, t i n),
    @MeasurableSpace.CountablyGenerated.mk Ω (MeasurableSpace.generateFrom _)
      ⟨_, countable_iUnion fun i => countable_iUnion (h1 i), rfl⟩, MeasurableSpace.generateFrom_le fun u hu => ?_, fun i => ?_⟩
  · obtain ⟨i, hu⟩ := mem_iUnion.1 hu
    obtain ⟨n, hn⟩ := mem_iUnion.1 hu
    exact h2 i n u hn
  · rw [measurable_iff_comap_le, ← MeasurableSpace.generateFrom_natGeneratingSequence (Y i),
      MeasurableSpace.comap_generateFrom]
    refine MeasurableSpace.generateFrom_le ?_
    rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
    exact sup_le_sup_right (MeasurableSpace.generateFrom_mono
      ((subset_iUnion (t i) n).trans (subset_iUnion (fun i => ⋃ n, t i n) i))) (B i) _ (h3 i n)

end CriticalFK.P1150
