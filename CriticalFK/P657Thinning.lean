import CriticalFK.P657Root

/-! P657: thinning an already thinned list preserves its original order. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P657

theorem nth_nested {p q : ℕ → Prop} (hq : (Set.ofPred q).Infinite)
    (hqp : ∀ j, q j → p j) (m : ℕ) :
    Nat.nth p (Nat.nth (fun j => q (Nat.nth p j)) m) = Nat.nth q m := by
  have hp : (Set.ofPred p).Infinite := hq.mono hqp
  apply Nat.nth_comp_of_strictMono (Nat.nth_strictMono hp)
  · intro j hj
    rw [Nat.range_nth_of_infinite hp]
    exact hqp j hj
  · intro hf
    exact (hq hf).elim

theorem sublist_nested {α : Type*} (u : ℕ → α) (p q : α → Prop)
    (hq : {j | q (u j)}.Infinite) (hqp : ∀ a, q a → p a) (m : ℕ) :
    u (Nat.nth (fun j => p (u j))
      (Nat.nth (fun j => q (u (Nat.nth (fun i => p (u i)) j))) m)) =
    u (Nat.nth (fun j => q (u j)) m) :=
  congrArg u (nth_nested hq (fun j => hqp (u j)) m)

end CriticalFK.P657

#print axioms CriticalFK.P657.nth_nested
