import CriticalFK.P495FiniteMatching

/-! P495: measurable choice from a countable collection, with an explicit empty-case value. -/
noncomputable section
open Set MeasureTheory
open scoped Classical
namespace CriticalFK.P495

theorem countable_measurable_choice {Ω I : Type*} [MeasurableSpace Ω]
    [MeasurableSpace (Option I)] [Countable I]
    {P : Ω → I → Prop} (hP : ∀ i, MeasurableSet {ω | P ω i}) :
    ∃ f : Ω → Option I, Measurable f ∧
      (∀ ω, f ω = none ↔ ¬ ∃ i, P ω i) ∧
      ∀ ω i, f ω = some i → P ω i := by
  let R : Ω → Option I → Prop := fun ω o => match o with
    | none => ¬ ∃ i, P ω i
    | some i => P ω i
  have hR (o : Option I) : MeasurableSet {ω | R ω o} := by
    cases o with
    | none => exact (measurableSet_some hP).compl
    | some i => exact hP i
  have hex (ω : Ω) : ∃ o, R ω o := by
    by_cases h : ∃ i, P ω i
    · obtain ⟨i, hi⟩ := h
      exact ⟨some i, hi⟩
    · exact ⟨none, h⟩
  obtain ⟨e, he⟩ := exists_surjective_nat (Option I)
  have hn (ω : Ω) : ∃ n, R ω (e n) := by
    obtain ⟨o, ho⟩ := hex ω
    obtain ⟨n, rfl⟩ := he o
    exact ⟨n, ho⟩
  let f : Ω → Option I := fun ω => e (Nat.find (hn ω))
  have hf (ω : Ω) : R ω (f ω) := Nat.find_spec (hn ω)
  refine ⟨f, (measurable_of_countable e).comp (measurable_find hn (fun n => hR (e n))), ?_, ?_⟩
  · intro ω
    constructor
    · intro h
      have hh := hf ω
      rwa [h] at hh
    · intro h
      cases heq : f ω with
      | none => rfl
      | some i => exact (h ⟨i, by have hh := hf ω; rwa [heq] at hh⟩).elim
  · intro ω i h
    have hh := hf ω
    rwa [h] at hh

#print axioms countable_measurable_choice
end CriticalFK.P495
