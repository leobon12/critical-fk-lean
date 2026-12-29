import CriticalFK.P38S43Readout

/-! A change of rational representatives is a bijection of active tree
vertices when it is a bijection of the children at each active parent. -/

noncomputable section
set_option autoImplicit false
open Set
open scoped Classical

namespace CriticalFK.P38

def treeReindex (J : List ℕ → ℕ → ℕ) : List ℕ → List ℕ
  | [] => []
  | i :: s => J (treeReindex J s) i :: treeReindex J s

theorem treeReindex_eq_nil_iff (J : List ℕ → ℕ → ℕ) (s : List ℕ) :
    treeReindex J s = [] ↔ s = [] := by
  cases s <;> simp [treeReindex]

theorem treeReindex_active {A B : List ℕ → Prop}
    {R S : List ℕ → ℕ → Prop} {J : List ℕ → ℕ → ℕ}
    (hB0 : B []) (hA : ∀ i s, A (i :: s) ↔ A s ∧ R s i)
    (hB : ∀ i s, B (i :: s) ↔ B s ∧ S s i)
    (hJ : ∀ s, A s → MapsTo (J (treeReindex J s)) {i | R s i}
      {j | S (treeReindex J s) j})
    {s : List ℕ} (hs : A s) : B (treeReindex J s) := by
  induction s with
  | nil => exact hB0
  | cons i s ih =>
    obtain ⟨hp, hi⟩ := (hA i s).1 hs
    exact (hB _ _).2 ⟨ih hp, hJ s hp hi⟩

theorem treeReindex_injective {A : List ℕ → Prop}
    {R : List ℕ → ℕ → Prop} {J : List ℕ → ℕ → ℕ}
    (hA : ∀ i s, A (i :: s) ↔ A s ∧ R s i)
    (hJ : ∀ s, A s → InjOn (J (treeReindex J s)) {i | R s i}) :
    InjOn (treeReindex J) {s | A s} := by
  intro s hs t ht he
  induction s generalizing t with
  | nil =>
    exact ((treeReindex_eq_nil_iff J t).1 he.symm).symm
  | cons i s ih =>
    cases t with
    | nil => simp [treeReindex] at he
    | cons j t =>
      obtain ⟨hs, hi⟩ := (hA i s).1 hs
      obtain ⟨ht, hj⟩ := (hA j t).1 ht
      obtain ⟨hij, hst⟩ := List.cons.inj he
      have hst' := ih hs ht hst
      subst t
      exact congrArg (fun n => n :: s) (hJ s hs hi hj hij)

theorem treeReindex_surjective {A B : List ℕ → Prop}
    {R S : List ℕ → ℕ → Prop} {J : List ℕ → ℕ → ℕ}
    (hA0 : A []) (hA : ∀ i s, A (i :: s) ↔ A s ∧ R s i)
    (hB : ∀ i s, B (i :: s) ↔ B s ∧ S s i)
    (hJ : ∀ s, A s → SurjOn (J (treeReindex J s)) {i | R s i}
      {j | S (treeReindex J s) j}) :
    SurjOn (treeReindex J) {s | A s} {s | B s} := by
  intro t ht
  induction t with
  | nil => exact ⟨[], hA0, rfl⟩
  | cons j t ih =>
    obtain ⟨ht, hj⟩ := (hB j t).1 ht
    obtain ⟨s, hs, he⟩ := ih ht
    obtain ⟨i, hi, hij⟩ := hJ s hs (he.symm ▸ hj)
    refine ⟨i :: s, (hA i s).2 ⟨hs, hi⟩, ?_⟩
    change J (treeReindex J s) i :: treeReindex J s = j :: t
    exact congrArg₂ List.cons hij he

theorem treeReindex_bijOn_nonroot {A B : List ℕ → Prop}
    {R S : List ℕ → ℕ → Prop} {J : List ℕ → ℕ → ℕ}
    (hA0 : A []) (hB0 : B [])
    (hA : ∀ i s, A (i :: s) ↔ A s ∧ R s i)
    (hB : ∀ i s, B (i :: s) ↔ B s ∧ S s i)
    (hJ : ∀ s, A s → BijOn (J (treeReindex J s)) {i | R s i}
      {j | S (treeReindex J s) j}) :
    BijOn (treeReindex J) {s | s ≠ [] ∧ A s} {s | s ≠ [] ∧ B s} := by
  refine ⟨?_, (treeReindex_injective hA (fun s hs => (hJ s hs).injOn)).mono
    (fun _ hs => hs.2), ?_⟩
  · intro s hs
    exact ⟨fun he => hs.1 ((treeReindex_eq_nil_iff J s).1 he),
      treeReindex_active hB0 hA hB (fun s hs => (hJ s hs).mapsTo) hs.2⟩
  · intro t ht
    obtain ⟨s, hs, he⟩ := treeReindex_surjective hA0 hA hB
      (fun s hs => (hJ s hs).surjOn) ht.2
    refine ⟨s, ⟨?_, hs⟩, he⟩
    rintro rfl
    exact ht.1 he.symm

#print axioms treeReindex_bijOn_nonroot

end CriticalFK.P38
