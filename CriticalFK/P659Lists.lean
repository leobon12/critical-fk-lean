import CriticalFK.P659Relabel

/-! P659: correspondence of ordered lists, including stable sorting. -/
noncomputable section
open scoped Classical
namespace CriticalFK.P659

theorem idxOf_map_perm (φ : Equiv.Perm ℕ) (l : List ℕ) (a : ℕ) :
    (l.map φ).idxOf (φ a)=l.idxOf a := by
  induction l with
  | nil => simp
  | cons b l ih =>
    by_cases h : b=a
    · subst b; simp
    · have hh : φ b≠φ a := fun he => h (φ.injective he)
      simp [List.idxOf_cons,h,Ne.symm h,hh,Ne.symm hh,ih]

theorem forall₂_pairs {α β : Type*} {R : α → β → Prop} {a : List α} {b : List β}
    (h : List.Forall₂ R a b) :
    ∃ l : List {p : α × β // R p.1 p.2}, l.map (fun p => p.1.1)=a ∧
      l.map (fun p => p.1.2)=b := by
  induction h with
  | nil => exact ⟨[],rfl,rfl⟩
  | @cons a b as bs hab hs ih =>
    obtain ⟨l,hl,hr⟩ := ih
    exact ⟨⟨(a,b),hab⟩::l,by simp [hl],by simp [hr]⟩

theorem forall₂_sort {α β : Type*} {R : α → β → Prop}
    {a : List α} {b : List β} (h : List.Forall₂ R a b)
    (r : α → α → Bool) (s : β → β → Bool)
    (hrs : ∀ a b c d, R a b → R c d → r a c=s b d) :
    List.Forall₂ R (a.mergeSort r) (b.mergeSort s) := by
  obtain ⟨l,rfl,rfl⟩ := forall₂_pairs h
  let q := fun (p p' : {p : α × β // R p.1 p.2}) => r p.1.1 p'.1.1
  rw [← List.map_mergeSort (r:=q) (by intros; rfl)]
  rw [← List.map_mergeSort (r:=q) (by
    intro p hp p' hp'; exact hrs _ _ _ _ p.2 p'.2)]
  induction l.mergeSort q with
  | nil => exact .nil
  | cons p ps ih => exact .cons p.2 ih

theorem forall₂_get {α β : Type*} {R : α → β → Prop}
    {a : List α} {b : List β} (h : List.Forall₂ R a b) (i : ℕ) :
    Option.Rel R a[i]? b[i]? := by
  induction h generalizing i with
  | nil => exact .none
  | cons hab hs ih =>
    cases i with
    | zero => exact .some hab
    | succ i => exact ih i

theorem forall₂_last {α β : Type*} {R : α → β → Prop}
    {a : List α} {b : List β} (h : List.Forall₂ R a b) :
    Option.Rel R a.getLast? b.getLast? := by
  induction h with
  | nil => exact .none
  | @cons a b as bs hab hs ih =>
    cases hs with
    | nil => exact .some hab
    | cons hc ht => simpa only [List.getLast?_cons_cons] using ih

theorem forall₂_map_eq {α β γ : Type*} {R : α → β → Prop}
    {a : List α} {b : List β} (h : List.Forall₂ R a b)
    (f : α → γ) (g : β → γ) (hfg : ∀ a b, R a b → f a=g b) :
    a.map f=b.map g := by
  induction h with
  | nil => rfl
  | cons hab hs ih => simp only [List.map_cons,hfg _ _ hab,ih]

theorem filter_map_perm (φ : Equiv.Perm ℕ) (l v : List ℕ) :
    (l.map φ).filter (· ∈ v.map φ)=(l.filter (· ∈ v)).map φ := by
  rw [List.filter_map]
  congr 1
  apply List.filter_congr
  intro a ha
  simp

theorem forall₂_map {α β γ δ : Type*} {R : α → β → Prop} {T : γ → δ → Prop}
    {a : List α} {b : List β} (h : List.Forall₂ R a b)
    (f : α → γ) (g : β → δ) (hfg : ∀ a b, R a b → T (f a) (g b)) :
    List.Forall₂ T (a.map f) (b.map g) := by
  induction h with
  | nil => exact .nil
  | cons hab hs ih => exact .cons (hfg _ _ hab) ih

theorem option_rel_list {α β : Type*} {R : α → β → Prop} {a : Option α} {b : Option β}
    (h : Option.Rel R a b) : List.Forall₂ R a.toList b.toList := by
  cases h with
  | none => exact .nil
  | some h => exact .cons h .nil

theorem forall₂_append {α β : Type*} {R : α → β → Prop} {a c : List α} {b d : List β}
    (h : List.Forall₂ R a b) (h' : List.Forall₂ R c d) : List.Forall₂ R (a++c) (b++d) := by
  induction h with
  | nil => exact h'
  | cons hab hs ih => exact .cons hab ih

theorem forall₂_members {α β : Type*} {R : α → β → Prop} {a : List α} {b : List β}
    (h : List.Forall₂ R a b) : List.Forall₂ (fun x y => x∈a ∧ y∈b ∧ R x y) a b := by
  induction h with
  | nil => exact .nil
  | cons hab hs ih =>
    exact .cons ⟨by simp,by simp,hab⟩
      (ih.imp fun x y h => ⟨List.mem_cons_of_mem _ h.1,List.mem_cons_of_mem _ h.2.1,h.2.2⟩)

theorem option_rel_enrich {α β : Type*} {R T : α → β → Prop} {a : Option α} {b : Option β}
    (h : Option.Rel R a b) (hT : ∀ x y, a=some x → b=some y → R x y → T x y) :
    Option.Rel T a b := by
  cases h with
  | none => exact .none
  | some h => exact .some (hT _ _ rfl rfl h)

theorem option_rel_right {α β : Type*} {R : α → β → Prop} {a : Option α} {b : Option β}
    (h : Option.Rel R a b) {y : β} (hy : b=some y) : ∃ x, a=some x ∧ R x y := by
  cases h with
  | none => cases hy
  | some h => cases hy; exact ⟨_,rfl,h⟩

#print axioms forall₂_sort
end CriticalFK.P659
