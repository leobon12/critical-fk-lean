import CriticalFK.P1292Outline

noncomputable section
open Set MeasureTheory
namespace CriticalFK.P1292
open I01

theorem equalizerRegular_of : EqualizerRegular := by
  intro c b
  have hs : freshEqualizer c b =
      ⋂ i : ℕ, ⋂ a : S12.Address, ⋂ (_ : a ≠ []),
        {x : BlockJoint c | (x.2.2.2.1 (some b) i).1 = false ∨
          payloadTree (x.2.1 b).2 i 0 a = P559.continuation c b i x a} := by
    ext x
    simp only [freshEqualizer, mem_setOf_eq, mem_iInter]
    constructor
    · intro h i a ha
      cases he : (x.2.2.2.1 (some b) i).1 with
      | false => exact Or.inl rfl
      | true => exact Or.inr (h i he a ha)
    · intro h i hi a ha
      exact (h i a ha).resolve_left (by simp [hi])
  rw [hs]
  constructor
  · apply isClosed_iInter
    intro i
    apply isClosed_iInter
    intro a
    apply isClosed_iInter
    intro ha
    exact (isClosed_eq (by fun_prop) continuous_const).union
      (isClosed_eq (by unfold payloadTree; fun_prop)
        (by unfold P559.continuation; fun_prop))
  · apply MeasurableSet.iInter
    intro i
    apply MeasurableSet.iInter
    intro a
    apply MeasurableSet.iInter
    intro ha
    exact (measurableSet_eq_fun (by fun_prop) measurable_const).union
      (measurableSet_eq_fun (by unfold payloadTree; fun_prop)
        (by unfold P559.continuation; fun_prop))

#print axioms equalizerRegular_of
end CriticalFK.P1292
