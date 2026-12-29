import CriticalFK.S12StatementsProjections

/-! Restricting an occurrence equivalence to a full protected star. -/
namespace CriticalFK.P664
open S12 Relation

lemma restrict_eqvGen {F : Type*} (r : F → F → Prop) (K : Set F)
    {x y : F} (h : EqvGen r x y) :
    (∀ z, EqvGen r x z → z ∈ K) →
      EqvGen (fun u v => u ∈ K ∧ v ∈ K ∧ r u v) x y := by
  induction h with
  | rel x y h =>
      intro hK
      exact .rel _ _ ⟨hK x (.refl _), hK y (.rel _ _ h), h⟩
  | refl x => exact fun _ => .refl _
  | symm x y h ih =>
      intro hK
      exact .symm _ _ (ih fun z hz => hK z (.trans _ _ _ (.symm _ _ h) hz))
  | trans x y z hxy hyz ihxy ihyz =>
      intro hK
      exact .trans _ _ _ (ihxy hK) (ihyz fun w hw => hK w (.trans _ _ _ hxy hw))

theorem U7_9b_of : S12.U7_9b := by
  intro F a he hs x hx y
  constructor
  · intro h
    exact restrict_eqvGen _ _ ((he x y).mp h)
      (fun z hz => hs x hx z ((he x z).mpr hz))
  · intro h
    exact (he x y).mpr (EqvGen.mono (fun _ _ h => h.2.2) _ _ h)

#print axioms U7_9b_of
end CriticalFK.P664
