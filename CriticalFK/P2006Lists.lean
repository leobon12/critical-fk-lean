import CriticalFK.P2006Defs

/-! P2006: the ordered list of the targets in O determines the ordered list of the targets in every smaller window P. -/
noncomputable section
open Set IGBlueprint
open scoped Classical
namespace CriticalFK.P2006
open K13 (Data)

/-- Entry number k of the sequence x among those in A (`P598.localTarget`). -/
def Entry {X : Type} (x : ℕ → X) (A : Set X) (k : ℕ) (v : X) : Prop := ∃ i, x i ∈ A ∧ Nat.count (fun l => x l ∈ A) i = k ∧ x i = v

theorem entry_one {X : Type} {x : ℕ → X} {A : Set X} {k : ℕ} {i i' : ℕ} (h : x i ∈ A) (h' : x i' ∈ A) (e : Nat.count (fun l => x l ∈ A) i = k)
    (e' : Nat.count (fun l => x l ∈ A) i' = k) : i = i' := Nat.count_injective (p := fun l => x l ∈ A) h h' (e.trans e'.symm)

theorem localTarget_iff (D : Data) (n : ℕ) (V : Window) (k : ℕ) (v : Sph) :
    P598.localTarget D.1 n V k = some v ↔ Entry (S11.targetPoint (P598.alone D.1) 0 n) (onSphere V) k v := by
  have hc : ∀ i, ((List.range i).filter fun l => decide (S11.targetPoint (P598.alone D.1) 0 n l ∈ onSphere V)).length =
      Nat.count (fun l => S11.targetPoint (P598.alone D.1) 0 n l ∈ onSphere V) i := fun i => by
    rw [Nat.count, List.countP_eq_length_filter]
  unfold P598.localTarget
  split_ifs with h
  · obtain ⟨a,b⟩ := h.choose_spec
    rw [hc] at b
    constructor
    · intro e; exact ⟨_,a,b,Option.some.inj e⟩
    · rintro ⟨i,h1,h2,rfl⟩; rw [entry_one h1 a h2 b]
  · refine ⟨fun e => by simp at e,?_⟩
    rintro ⟨i,h1,h2,-⟩
    exact absurd ⟨i,h1,(hc i).trans h2⟩ h

/-- Every entry of the smaller list is found by counting in the larger list. -/
theorem entry_sub {X : Type} {x : ℕ → X} {A B : Set X} (h : B ⊆ A) (k : ℕ) (v : X) :
    Entry x B k v ↔ ∃ a, Entry x A a v ∧ v ∈ B ∧ ((Finset.range a).filter fun b => ∃ w ∈ B, Entry x A b w).card = k := by
  have key : ∀ i, x i ∈ A → ((Finset.range (Nat.count (fun l => x l ∈ A) i)).filter fun b => ∃ w ∈ B, Entry x A b w).card = Nat.count (fun l => x l ∈ B) i := fun i hi => by
    rw [Nat.count_eq_card_filter_range (fun l => x l ∈ B)]
    symm
    refine Finset.card_bij (fun l _ => Nat.count (fun l => x l ∈ A) l) ?_ ?_ ?_
    · intro l hl
      obtain ⟨h1,h2⟩ := Finset.mem_filter.1 hl
      exact Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.count_strict_mono (p := fun l => x l ∈ A) (h h2) (Finset.mem_range.1 h1)),x l,h2,l,h h2,rfl,rfl⟩
    · intro l hl l' hl' e
      exact Nat.count_injective (p := fun l => x l ∈ A) (h (Finset.mem_filter.1 hl).2) (h (Finset.mem_filter.1 hl').2) e
    · intro b hb
      obtain ⟨h1,w,hw,l,l1,l2,rfl⟩ := Finset.mem_filter.1 hb
      refine ⟨l,Finset.mem_filter.2 ⟨Finset.mem_range.2 ?_,hw⟩,l2⟩
      by_contra hn
      have := Nat.count_monotone (fun l => x l ∈ A) (not_lt.1 hn)
      exact absurd (Finset.mem_range.1 h1) (by omega)
  constructor
  · rintro ⟨i,h1,h2,rfl⟩
    exact ⟨_,⟨i,h h1,rfl,rfl⟩,h1,(key i (h h1)).trans h2⟩
  · rintro ⟨a,⟨i,h1,h2,rfl⟩,h3,h4⟩
    refine ⟨i,h3,?_,rfl⟩
    rw [← key i h1,h2]; exact h4

/-- **Equal lists in O give equal lists in P ⊆ O.** -/
theorem lists_smaller {D E : Data} {n m : ℕ} {P O : Window} (h : points P ⊆ points O) (he : ∀ i, P598.localTarget D.1 n O i = P598.localTarget E.1 m O i) (i : ℕ) :
    P598.localTarget D.1 n P i = P598.localTarget E.1 m P i := by
  have hs : onSphere P ⊆ onSphere O := image_mono h
  have e : ∀ a v, Entry (S11.targetPoint (P598.alone D.1) 0 n) (onSphere O) a v ↔ Entry (S11.targetPoint (P598.alone E.1) 0 m) (onSphere O) a v := fun a v => by
    rw [← localTarget_iff,← localTarget_iff,he]
  refine Option.ext fun v => ?_
  rw [localTarget_iff,localTarget_iff,entry_sub hs,entry_sub hs]
  simp only [e]

end CriticalFK.P2006
#print axioms CriticalFK.P2006.lists_smaller
