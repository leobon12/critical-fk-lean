import Mathlib.Data.Nat.Count
import Mathlib.Data.Finset.Card

/-! P2043, part 3: **numbering again inside a part.** Two sets S, T of natural numbers with the same number of elements are matched by rank (`Rel`); if subsets S', T' correspond under
this matching, then matched elements have the same rank in S' and T' too (`Rel.sub`). -/
open Finset
open scoped Classical
namespace CriticalFK.P2043

/-- i in S and j in T have the same rank. -/
def Rel (S T : ℕ → Prop) (i j : ℕ) : Prop := S i ∧ T j ∧ Nat.count S i = Nat.count T j

/-- S and T have the same ranks. -/
def Even (S T : ℕ → Prop) : Prop := ∀ k, (∃ i, S i ∧ Nat.count S i = k) ↔ ∃ j, T j ∧ Nat.count T j = k

theorem range_count (f : ℕ → Bool) (i : ℕ) : ((List.range i).filter f).length = Nat.count (fun l => f l = true) i := by
  induction i with
  | zero => simp
  | succ i ih => rw [List.range_succ, List.filter_append, List.length_append, ih, Nat.count_succ]; by_cases h : f i = true <;> simp [h]

theorem rank_inj {S : ℕ → Prop} {i j : ℕ} (hi : S i) (hj : S j) (h : Nat.count S i = Nat.count S j) : i = j := Nat.count_injective hi hj h

theorem rank_lt {S T : ℕ → Prop} {i j l k : ℕ} (h : Rel S T i j) (h' : Rel S T l k) : l < i ↔ k < j := by
  have key : ∀ {S : ℕ → Prop} {l i : ℕ}, S l → (l < i ↔ Nat.count S l < Nat.count S i) := fun {S l i} hl =>
    ⟨fun h => Nat.count_strict_mono hl h,fun h => not_le.1 fun hn => absurd (Nat.count_monotone S hn) (not_le.2 h)⟩
  rw [key h'.1, key h'.2.1, h'.2.2, h.2.2]

theorem Even.symm {S T : ℕ → Prop} (h : Even S T) : Even T S := fun k => (h k).symm
theorem Rel.symm {S T : ℕ → Prop} {i j : ℕ} (h : Rel S T i j) : Rel T S j i := ⟨h.2.1,h.1,h.2.2.symm⟩
theorem Even.right {S T : ℕ → Prop} (h : Even S T) {i : ℕ} (hi : S i) : ∃ j, Rel S T i j := by
  obtain ⟨j,h1,h2⟩ := (h _).1 ⟨i,hi,rfl⟩; exact ⟨j,hi,h1,h2.symm⟩
theorem Even.left {S T : ℕ → Prop} (h : Even S T) {j : ℕ} (hj : T j) : ∃ i, Rel S T i j := by
  obtain ⟨i,h1,h2⟩ := (h _).2 ⟨j,hj,rfl⟩; exact ⟨i,h1,hj,h2⟩

variable {S T S' T' : ℕ → Prop}

/-- **Ranks in corresponding parts.** -/
theorem Rel.sub (hE : Even S T) (hS : ∀ i, S' i → S i) (hT : ∀ j, T' j → T j) (hR : ∀ i j, Rel S T i j → (S' i ↔ T' j)) {i j : ℕ}
    (h : Rel S T i j) (hi : S' i) : Rel S' T' i j := by
  refine ⟨hi,(hR i j h).1 hi,?_⟩
  rw [Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range]
  choose! f hf using fun l (hl : S l) => hE.right hl
  refine card_bij (fun l _ => f l) (fun l hl => ?_) (fun l hl k hk e => ?_) fun k hk => ?_
  · obtain ⟨h1,h2⟩ := mem_filter.1 hl
    have hl := hf l (hS l h2)
    exact mem_filter.2 ⟨mem_range.2 ((rank_lt h hl).1 (mem_range.1 h1)),(hR _ _ hl).1 h2⟩
  · have a := hf l (hS l (mem_filter.1 hl).2)
    have b := hf k (hS k (mem_filter.1 hk).2)
    exact rank_inj a.1 b.1 (a.2.2.trans (by rw [e]; exact b.2.2.symm))
  · obtain ⟨h1,h2⟩ := mem_filter.1 hk
    obtain ⟨l,hl⟩ := hE.left (hT k h2)
    refine ⟨l,mem_filter.2 ⟨mem_range.2 ((rank_lt h hl).2 (mem_range.1 h1)),(hR _ _ hl).2 h2⟩,?_⟩
    have := hf l hl.1
    exact rank_inj this.2.1 hl.2.1 (this.2.2.symm.trans hl.2.2)

theorem Even.sub (hE : Even S T) (hS : ∀ i, S' i → S i) (hT : ∀ j, T' j → T j) (hR : ∀ i j, Rel S T i j → (S' i ↔ T' j)) : Even S' T' := by
  intro k
  constructor
  · rintro ⟨i,hi,rfl⟩
    obtain ⟨j,hj⟩ := hE.right (hS i hi)
    have := hj.sub hE hS hT hR hi
    exact ⟨j,this.2.1,this.2.2.symm⟩
  · rintro ⟨j,hj,rfl⟩
    obtain ⟨i,hi⟩ := hE.left (hT j hj)
    have := hi.sub hE hS hT hR ((hR i j hi).2 hj)
    exact ⟨i,this.1,this.2.2⟩

/-- If all numbers belong to S and T, the matching is the identity. -/
theorem Rel.eq (hS : ∀ i, S i) (hT : ∀ i, T i) {i j : ℕ} (h : Rel S T i j) : i = j := by
  have := h.2.2
  have e : ∀ {S : ℕ → Prop}, (∀ i, S i) → ∀ i, Nat.count S i = i := fun {S} h i => by
    rw [Nat.count_eq_card_filter_range, filter_true_of_mem fun x _ => h x, card_range]
  rwa [e hS, e hT] at this

end CriticalFK.P2043
#print axioms CriticalFK.P2043.Even.sub
