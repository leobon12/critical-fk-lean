import CriticalFK.P73SubmapPermutations

noncomputable section
open scoped Classical
namespace CriticalFK.P73
open Equiv

variable {α : Type} [Finite α]

def hitsSubset (f : Perm α) (S : Set α) (x : α) : Prop :=
  ∃ a : S, f.SameCycle x a.val

theorem hitsSubset_mem (f : Perm α) (S : Set α) (x : S) : hitsSubset f S x.val := ⟨x, .rfl⟩

theorem hitsSubset_cycle (f : Perm α) (S : Set α) {x y : α} (h : f.SameCycle x y) :
    hitsSubset f S x ↔ hitsSubset f S y :=
  ⟨fun ⟨a, ha⟩ => ⟨a, h.symm.trans ha⟩, fun ⟨a, ha⟩ => ⟨a, h.trans ha⟩⟩

theorem hitsSubset_step (f : Perm α) (S : Set α) (x : α) :
    hitsSubset f S (f x) ↔ hitsSubset f S x :=
  hitsSubset_cycle f S (Perm.SameCycle.apply_left .rfl)

theorem hitsSubset_class (f : Perm α) (S : Set α) (x : α) :
    hitsSubset f S x ↔ cycleClass f x ∈ survivingCycles f S := by
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨a, (cycleClass_eq_iff f _ _).mpr ha.symm⟩
  · rintro ⟨a, ha⟩
    exact ⟨a, (cycleClass_eq_iff f _ _).mp ha.symm⟩

def missedPoints (f : Perm α) (S : Set α) : Set α := {x | ¬ hitsSubset f S x}

abbrev missedCycles (f : Perm α) (S : Set α) :=
  ↥((survivingCycles f S)ᶜ : Set (CycleClass f))

def missedCycleEquiv (f : Perm α) (S : Set α) :
    CycleClass (returnPerm f (missedPoints f S)) ≃ missedCycles f S :=
  componentLabelEquiv _
    (fun a => ⟨cycleClass f a.val, fun h => a.property ((hitsSubset_class f S _).mpr h)⟩)
    (by
      rintro ⟨c, hc⟩
      obtain ⟨x, rfl⟩ := Quot.exists_rep c
      have hx : x ∈ missedPoints f S := fun h => hc ((hitsSubset_class f S x).mp h)
      exact ⟨⟨x, hx⟩, rfl⟩)
    (fun a b => by
      rw [permGraph_reachable_iff, returnPerm_sameCycle]
      exact ⟨fun h => Subtype.ext ((cycleClass_eq_iff f _ _).mpr h),
        fun h => (cycleClass_eq_iff f _ _).mp (congrArg Subtype.val h)⟩)

theorem cycleCount_return_missed (f : Perm α) (S : Set α) :
    cycleCount (returnPerm f S) + Nat.card (missedCycles f S) = cycleCount f := by
  rw [return_cycle_count]
  have h := Nat.card_congr (Equiv.Set.sumCompl (survivingCycles f S))
  rw [Nat.card_sum] at h
  exact h

theorem hitsSubset_supported (f g : Perm α) (S : Set α)
    (hg : ∀ x, g x ∈ S ↔ x ∈ S) (hfix : ∀ x, x ∉ S → g x = x) :
    ∀ x, hitsSubset (g * f) S x ↔ hitsSubset f S x := by
  have hs : ∀ (q : Perm α) (x : α), hitsSubset q S (g x) ↔ hitsSubset q S x := by
    intro q x
    by_cases hx : x ∈ S
    · exact iff_of_true (hitsSubset_mem q S ⟨g x, (hg x).mpr hx⟩)
        (hitsSubset_mem q S ⟨x, hx⟩)
    · rw [hfix x hx]
  have hv : ∀ x, hitsSubset f S ((g * f) x) = hitsSubset f S x := by
    intro x
    exact propext ((hs f (f x)).trans (hitsSubset_step f S x))
  have hw : ∀ x, hitsSubset (g * f) S (f x) = hitsSubset (g * f) S x := by
    intro x
    apply propext
    exact (hs (g * f) (f x)).symm.trans (hitsSubset_step (g * f) S x)
  intro x
  constructor
  · rintro ⟨a, ha⟩
    exact (cycle_invariant (g * f) (hitsSubset f S) hv ha).mpr (hitsSubset_mem f S a)
  · rintro ⟨a, ha⟩
    exact (cycle_invariant f (hitsSubset (g * f) S) hw ha).mpr (hitsSubset_mem (g * f) S a)

theorem return_missed_supported (f g : Perm α) (S : Set α)
    (hg : ∀ x, g x ∈ S ↔ x ∈ S) (hfix : ∀ x, x ∉ S → g x = x) :
    cycleCount (returnPerm (g * f) (missedPoints (g * f) S)) =
      cycleCount (returnPerm f (missedPoints f S)) := by
  have hset : missedPoints (g * f) S = missedPoints f S := by
    ext x
    exact not_congr (hitsSubset_supported f g S hg hfix x)
  rw [hset]
  have hfm : ∀ x, f x ∈ missedPoints f S ↔ x ∈ missedPoints f S :=
    fun x => not_congr (hitsSubset_step f S x)
  have hgm : ∀ x, (g * f) x ∈ missedPoints f S ↔ x ∈ missedPoints f S := by
    intro x
    have hx : hitsSubset f S ((g * f) x) ↔ hitsSubset f S x :=
      ((hitsSubset_supported f g S hg hfix _).symm.trans
        (hitsSubset_step (g * f) S x)).trans (hitsSubset_supported f g S hg hfix x)
    exact not_congr hx
  rw [returnPerm_subtype _ _ hfm, returnPerm_subtype _ _ hgm]
  congr 1
  apply Equiv.ext
  intro a
  apply Subtype.ext
  change g (f a.val) = f a.val
  apply hfix
  intro hm
  apply a.property
  exact (hitsSubset_step f S a.val).mp (hitsSubset_mem f S ⟨f a.val, hm⟩)

theorem missed_count_supported (f g : Perm α) (S : Set α)
    (hg : ∀ x, g x ∈ S ↔ x ∈ S) (hfix : ∀ x, x ∉ S → g x = x) :
    Nat.card (missedCycles (g * f) S) = Nat.card (missedCycles f S) := by
  rw [← Nat.card_congr (missedCycleEquiv (g * f) S),
    ← Nat.card_congr (missedCycleEquiv f S)]
  exact return_missed_supported f g S hg hfix

theorem return_count_balance (f g : Perm α) (S : Set α)
    (hg : ∀ x, g x ∈ S ↔ x ∈ S) (hfix : ∀ x, x ∉ S → g x = x) :
    cycleCount (returnPerm (g * f) S) + cycleCount f =
      cycleCount (returnPerm f S) + cycleCount (g * f) := by
  have hf := cycleCount_return_missed f S
  have hg' := cycleCount_return_missed (g * f) S
  rw [missed_count_supported f g S hg hfix] at hg'
  omega

#print axioms cycleCount_return_missed
#print axioms return_count_balance
end CriticalFK.P73
