import CriticalFK.P73LoopSeparation

noncomputable section
open scoped Classical
namespace CriticalFK.P73
open Equiv

variable {α : Type} [Finite α]

theorem return_exists (f : Perm α) (S : Set α) (a : S) :
    ∃ k : ℕ, 0 < k ∧ f^[k] a.val ∈ S := by
  refine ⟨Function.minimalPeriod f a.val, ?_, ?_⟩
  · exact Function.minimalPeriod_pos_of_mem_periodicPts (f.injective.mem_periodicPts a.val)
  · rw [Function.iterate_minimalPeriod]
    exact a.property

def returnTime (f : Perm α) (S : Set α) (a : S) : ℕ := Nat.find (return_exists f S a)

theorem returnTime_pos (f : Perm α) (S : Set α) (a : S) : 0 < returnTime f S a :=
  (Nat.find_spec (return_exists f S a)).1

theorem returnTime_mem (f : Perm α) (S : Set α) (a : S) :
    f^[returnTime f S a] a.val ∈ S := (Nat.find_spec (return_exists f S a)).2

theorem returnTime_le (f : Perm α) (S : Set α) (a : S) {k : ℕ}
    (hk : 0 < k) (hm : f^[k] a.val ∈ S) : returnTime f S a ≤ k :=
  Nat.find_min' (return_exists f S a) ⟨hk, hm⟩

def returnMap (f : Perm α) (S : Set α) (a : S) : S :=
  ⟨f^[returnTime f S a] a.val, returnTime_mem f S a⟩

theorem returnMap_injective (f : Perm α) (S : Set α) :
    Function.Injective (returnMap f S) := by
  have step : ∀ a b : S, returnTime f S a ≤ returnTime f S b →
      returnMap f S a = returnMap f S b → a = b := by
    intro a b hab he
    have he' : f^[returnTime f S a] a.val = f^[returnTime f S b] b.val :=
      congrArg Subtype.val he
    have hx : a.val = f^[returnTime f S b - returnTime f S a] b.val := by
      apply (f.injective.iterate (returnTime f S a))
      rw [← Function.iterate_add_apply, Nat.add_sub_of_le hab]
      exact he'
    have hd : returnTime f S b - returnTime f S a = 0 := by
      by_contra hn
      have hmin := returnTime_le f S b (Nat.pos_of_ne_zero hn) (hx ▸ a.property)
      have hp := returnTime_pos f S a
      omega
    apply Subtype.ext
    simpa [hd] using hx
  intro a b he
  rcases le_total (returnTime f S a) (returnTime f S b) with h | h
  · exact step a b h he
  · exact (step b a h he.symm).symm

/-- The first-return permutation on an arbitrary subset of a finite permutation.
It retains the original cyclic order and removes all discarded occurrences. -/
def returnPerm (f : Perm α) (S : Set α) : Perm S :=
  Equiv.ofBijective (returnMap f S)
    ⟨returnMap_injective f S, Finite.surjective_of_injective (returnMap_injective f S)⟩

theorem returnPerm_apply (f : Perm α) (S : Set α) (a : S) :
    (returnPerm f S a).val = f^[returnTime f S a] a.val := rfl

theorem returnPerm_cycle_step (f : Perm α) (S : Set α) (a : S) :
    f.SameCycle a.val (returnPerm f S a).val :=
  (permGraph_reachable_iff _ _ _).mp (permGraph_iterate f a.val _)

theorem returnPerm_iterate_sameCycle (f : Perm α) (S : Set α) :
    ∀ k : ℕ, ∀ a b : S, f^[k] a.val = b.val → (returnPerm f S).SameCycle a b := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro a b he
    by_cases hk : k = 0
    · subst k
      have hab : a = b := Subtype.ext he
      rw [hab]
    · have hp := returnTime_pos f S a
      have hle := returnTime_le f S a (Nat.pos_of_ne_zero hk) (he ▸ b.property)
      have hr : f^[k - returnTime f S a] (returnPerm f S a).val = b.val := by
        rw [returnPerm_apply, ← Function.iterate_add_apply, Nat.sub_add_cancel hle]
        exact he
      have hc := ih (k - returnTime f S a) (by omega) (returnPerm f S a) b hr
      exact (Perm.SameCycle.apply_right (Perm.SameCycle.rfl :
        (returnPerm f S).SameCycle a a)).trans hc

theorem returnPerm_sameCycle (f : Perm α) (S : Set α) (a b : S) :
    (returnPerm f S).SameCycle a b ↔ f.SameCycle a.val b.val := by
  constructor
  · intro h
    apply (cycleClass_eq_iff f _ _).mp
    apply cycle_invariant (returnPerm f S) (fun x => cycleClass f x.val) _ h
    intro x
    exact (cycleClass_eq_iff f _ _).mpr (returnPerm_cycle_step f S x).symm
  · intro h
    obtain ⟨k, hk⟩ := h.exists_nat_pow_eq
    exact returnPerm_iterate_sameCycle f S k a b (by simpa only [Perm.coe_pow] using hk)

theorem returnPerm_apply_of (f : Perm α) (S : Set α) (a : S) {k : ℕ}
    (hk : 0 < k) (hm : f^[k] a.val ∈ S)
    (hmin : ∀ i : ℕ, 0 < i → i < k → f^[i] a.val ∉ S) :
    (returnPerm f S a).val = f^[k] a.val := by
  have hle := returnTime_le f S a hk hm
  have he : returnTime f S a = k := by
    by_contra hne
    exact hmin _ (returnTime_pos f S a) (by omega) (returnTime_mem f S a)
  rw [returnPerm_apply, he]

theorem returnPerm_apply_one (f : Perm α) (S : Set α) (a : S) (ha : f a.val ∈ S) :
    (returnPerm f S a).val = f a.val := by
  exact returnPerm_apply_of f S a (k := 1) (by omega) ha (by intro i hi hi'; omega)

theorem returnPerm_univ (f : Perm α) (a : (Set.univ : Set α)) :
    (returnPerm f Set.univ a).val = f a.val := returnPerm_apply_one f _ _ (Set.mem_univ _)

theorem returnPerm_subtype (f : Perm α) (S : Set α) (hS : ∀ a, f a ∈ S ↔ a ∈ S) :
    returnPerm f S = f.subtypePerm hS := by
  apply Equiv.ext
  intro a
  apply Subtype.ext
  exact returnPerm_apply_one f S a ((hS a.val).mpr a.property)

def survivingCycles (f : Perm α) (S : Set α) : Set (CycleClass f) :=
  {c | ∃ a : S, cycleClass f a.val = c}

def returnCycleEquiv (f : Perm α) (S : Set α) :
    CycleClass (returnPerm f S) ≃ survivingCycles f S :=
  componentLabelEquiv (permGraph (returnPerm f S))
    (fun a => ⟨cycleClass f a.val, a, rfl⟩) (by
      rintro ⟨c, a, rfl⟩
      exact ⟨a, rfl⟩) (fun a b => by
      rw [permGraph_reachable_iff, returnPerm_sameCycle]
      exact ⟨fun h => Subtype.ext ((cycleClass_eq_iff f _ _).mpr h),
        fun h => (cycleClass_eq_iff f _ _).mp (congrArg Subtype.val h)⟩)

theorem return_cycle_count (f : Perm α) (S : Set α) :
    cycleCount (returnPerm f S) = Nat.card (survivingCycles f S) :=
  Nat.card_congr (returnCycleEquiv f S)

#print axioms returnMap_injective
#print axioms returnPerm_sameCycle
#print axioms return_cycle_count
end CriticalFK.P73
