import CriticalFK.P908Couple

/-! P1698: couplings which are good up to a small probability, one for each index, give one coupling of the WHOLE sequence which is good
almost surely (Dudley, Skorokhod), when nearness to `y` is stable under small changes of finitely or countably many readings of `y`. -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal Classical unitInterval
namespace CriticalFK.P1698
open P191

variable {E F X : Type} [MeasurableSpace E] [MeasurableSpace F]

/-- The points of `D` whose reading is near the reading of `y₀`. -/
def around [TopologicalSpace X] (f : F → X) (D : Set F) (y₀ : F) : Filter F := comap f (𝓝 (f y₀)) ⊓ 𝓟 D

/-- Countably many cells, such that two points of one cell lie in one of the given neighbourhoods. -/
theorem cells [TopologicalSpace X] [SecondCountableTopology X] [MeasurableSpace X] [OpensMeasurableSpace X] {f : F → X} (hf : Measurable f)
    {D : Set F} (hD : D.Nonempty) {G : F → Set (F × F)} (hG : ∀ y₀ ∈ D, G y₀ ∈ around f D y₀ ×ˢ around f D y₀) :
    ∃ (c : F → ℕ) (r : ℕ → F), Measurable c ∧ (∀ n, r n ∈ D) ∧ ∀ y ∈ D, ∀ y' ∈ D, c y = c y' → (y, y') ∈ G (r (c y)) := by
  have h1 : ∀ y₀ : D, ∃ U : Set X, IsOpen U ∧ f y₀ ∈ U ∧ ∀ y ∈ D, ∀ y' ∈ D, f y ∈ U → f y' ∈ U → (y, y') ∈ G y₀ := by
    rintro ⟨y₀, h0⟩
    obtain ⟨A, hA, hAG⟩ := mem_prod_same_iff.1 (hG y₀ h0)
    obtain ⟨V, hV, hVA⟩ := mem_inf_principal.1 hA
    obtain ⟨U, hUV, hU, h0U⟩ := mem_nhds_iff.1 hV
    exact ⟨U, hU, h0U, fun y hy y' hy' h h' => hAG ⟨hVA (hUV h) hy, hVA (hUV h') hy'⟩⟩
  choose U hU h0 hUG using h1
  obtain ⟨S, hS, hSU⟩ := TopologicalSpace.isOpen_iUnion_countable U hU
  obtain ⟨d, hd⟩ := hD
  have hSne : S.Nonempty := by
    have : f d ∈ ⋃ i, U i := mem_iUnion.2 ⟨⟨d, hd⟩, h0 _⟩
    rw [← hSU] at this
    obtain ⟨i, hi, -⟩ := mem_iUnion₂.1 this
    exact ⟨i, hi⟩
  obtain ⟨r, hr⟩ := hS.exists_eq_range hSne
  have hcov : ∀ y ∈ D, ∃ n, f y ∈ U (r n) := fun y hy => by
    have : f y ∈ ⋃ i, U i := mem_iUnion.2 ⟨⟨y, hy⟩, h0 _⟩
    rw [← hSU] at this
    obtain ⟨i, hi, h⟩ := mem_iUnion₂.1 this
    rw [hr] at hi
    obtain ⟨n, rfl⟩ := hi
    exact ⟨n, h⟩
  have hex : ∀ y, ∃ n, f y ∈ U (r n) ∨ ¬ ∃ m, f y ∈ U (r m) := fun y => by
    by_cases h : ∃ m, f y ∈ U (r m)
    · exact h.imp fun n hn => Or.inl hn
    · exact ⟨0, Or.inr h⟩
  have hm : ∀ n, MeasurableSet {y | f y ∈ U (r n)} := fun n => hf (hU _).measurableSet
  refine ⟨fun y => Nat.find (hex y), fun n => r n, measurable_find _ fun n => ?_, fun n => (r n).2, fun y hy y' hy' h => ?_⟩
  · have : {y | f y ∈ U (r n) ∨ ¬ ∃ m, f y ∈ U (r m)} = {y | f y ∈ U (r n)} ∪ (⋃ m, {y | f y ∈ U (r m)})ᶜ := by
      ext y; simp
    rw [this]; exact (hm n).union (MeasurableSet.iUnion hm).compl
  · have k := (Nat.find_spec (hex y)).resolve_right fun h => h (hcov y hy)
    have k' := (Nat.find_spec (hex y')).resolve_right fun h => h (hcov y' hy')
    dsimp only at h
    rw [← h] at k'
    exact hUG _ y hy y' hy' k k'

end CriticalFK.P1698
