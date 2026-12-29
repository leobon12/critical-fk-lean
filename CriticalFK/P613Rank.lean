import Mathlib.Data.Set.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Order.Interval.Finset.Nat

noncomputable section
set_option autoImplicit false
open Set
open scoped Classical
namespace CriticalFK.P613

/-- Counting predecessors enumerates an infinite strict total order whose
initial segments are finite. -/
theorem rank_bijective {α : Type*} [Infinite α] (r : α → α → Prop)
    (hi : ∀ x, ¬ r x x) (ht : ∀ {x y z}, r x y → r y z → r x z)
    (hc : ∀ x y, x ≠ y → r x y ∨ r y x)
    (hf : ∀ x, {y | r y x}.Finite) :
    Function.Bijective (fun x => {y | r y x}.ncard) := by
  let rank := fun x => {y | r y x}.ncard
  have hm {x y : α} (h : r x y) : rank x < rank y := by
    apply Set.ncard_lt_ncard _ (hf y)
    refine ⟨fun z hz => ht hz h, ?_⟩
    intro hsub
    exact hi x (hsub h)
  have hinj : Function.Injective rank := by
    intro x y he
    by_contra hn
    rcases hc x y hn with h | h
    · exact (hm h).ne he
    · exact (hm h).ne he.symm
  refine ⟨hinj, fun n => ?_⟩
  have hex : ∃ x, n ≤ rank x := by
    by_contra! hn
    have hfin : (Set.range rank).Finite := (Set.finite_Iio n).subset (by
      rintro k ⟨x, rfl⟩
      exact hn x)
    exact (Set.infinite_range_of_injective hinj) hfin
  obtain ⟨x, hx⟩ := hex
  rcases hx.eq_or_lt with he | hl
  · exact ⟨x, he.symm⟩
  · letI : Fintype {y // r y x} := (hf x).fintype
    let f : {y // r y x} → Fin (rank x) := fun y => ⟨rank y.val, hm y.property⟩
    have hb : Function.Bijective f := by
      apply (Fintype.bijective_iff_injective_and_card f).2
      refine ⟨?_, ?_⟩
      · intro y z he
        exact Subtype.ext (hinj (congrArg Fin.val he))
      · rw [Fintype.card_fin, ← Nat.card_eq_fintype_card]
        rfl
    obtain ⟨y, hy⟩ := hb.2 ⟨n, hl⟩
    exact ⟨y.val, congrArg Fin.val hy⟩

#print axioms rank_bijective
end CriticalFK.P613
