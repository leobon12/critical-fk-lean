import CriticalFK.P323AtomCode

noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal Classical
namespace CriticalFK.P323

variable {L Y : Type*} [MeasurableSpace L] [MeasurableSpace Y]
    [StandardBorelSpace Y]

/-- The defaulted first matching index is jointly measurable, including off-support inputs. -/
theorem measurable_tag {c : S14.AtomCatalogue L Y} (hc : c.IsMeasurable) :
    Measurable fun p : L × Y => c.tag p.1 p.2 := by
  let P (p : L × Y) (j : ℕ) := j < c.count p.1 ∧ c.value p.1 j = p.2
  have hm (j : ℕ) : MeasurableSet {p | P p j} :=
    (measurableSet_lt measurable_const (hc.1.comp measurable_fst)).inter
      (measurableSet_eq_fun ((hc.2.1 j).comp measurable_fst) measurable_snd)
  let Q (p : L × Y) (j : ℕ) := P p j ∨ (j = 0 ∧ ¬∃ i, P p i)
  have hex (p : L × Y) : ∃ j, Q p j := by
    by_cases h : ∃ j, P p j
    · obtain ⟨j, hj⟩ := h
      exact ⟨j, Or.inl hj⟩
    · exact ⟨0, Or.inr ⟨rfl, h⟩⟩
  have hmex : MeasurableSet {p | ∃ i, P p i} := by
    simpa only [ofPred_exists] using MeasurableSet.iUnion hm
  have hq (j : ℕ) : MeasurableSet {p | Q p j} :=
    (hm j).union ((MeasurableSet.const _).inter hmex.compl)
  convert measurable_find hex hq using 1
  funext p
  unfold S14.AtomCatalogue.tag
  change (if h : ∃ j, P p j then Nat.find h else 0) = Nat.find (hex p)
  split_ifs with h
  · apply le_antisymm
    · apply Nat.find_min' h
      rcases Nat.find_spec (hex p) with h1 | h2
      · exact h1
      · exact (h2.2 h).elim
    · exact Nat.find_min' (hex p) (Or.inl (Nat.find_spec h))
  · symm
    exact Nat.eq_zero_of_le_zero (Nat.find_min' (hex p) (Or.inr ⟨rfl, h⟩))

omit [MeasurableSpace L] [MeasurableSpace Y] [StandardBorelSpace Y] in
theorem tag_spec {c : S14.AtomCatalogue L Y} {l : L} {y : Y}
    (h : y ∈ carrier (c.count l, c.value l)) :
    c.tag l y < c.count l ∧ c.value l (c.tag l y) = y := by
  change ∃ j, j < c.count l ∧ c.value l j = y at h
  unfold S14.AtomCatalogue.tag
  rw [dite_eq_left h]
  exact Nat.find_spec h

/-- The tag-recovery event is measurable because it is precisely finite-carrier membership. -/
theorem measurableSet_tag_spec {c : S14.AtomCatalogue L Y} (hc : c.IsMeasurable) :
    MeasurableSet {p : L × Y |
      c.tag p.1 p.2 < c.count p.1 ∧ c.value p.1 (c.tag p.1 p.2) = p.2} := by
  convert measurable_carrier hc.1 hc.2.1 using 1
  ext p
  exact ⟨fun h => ⟨c.tag p.1 p.2, h⟩, fun h => tag_spec h⟩

end CriticalFK.P323
