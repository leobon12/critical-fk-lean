import CriticalFK.S03StatementsCombinatorics
import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.BigOperators.Fin

/-! Enumeration of rings with a specified first outer base. -/
noncomputable section
open scoped Classical BigOperators
namespace CriticalFK.P73
open S03

abbrev BoolWords (α : Type*) [Fintype α] (k : ℕ) :=
  {w : α → Bool // (Finset.univ.filter (fun i => w i = true)).card = k}

def boolWordsEquivFinsets (α : Type*) [Fintype α] (k : ℕ) :
    BoolWords α k ≃ {s : Finset α // s.card = k} where
  toFun w := ⟨Finset.univ.filter (fun i => w.val i = true), w.property⟩
  invFun s := ⟨fun i => decide (i ∈ s.val), by simpa using s.property⟩
  left_inv w := by
    apply Subtype.ext
    funext i
    simp
  right_inv s := by
    apply Subtype.ext
    simp

lemma card_boolWords (α : Type*) [Fintype α] (k : ℕ) :
    Nat.card (BoolWords α k) = Nat.choose (Fintype.card α) k := by
  rw [Nat.card_congr (boolWordsEquivFinsets α k), Nat.card_eq_fintype_card,
    Fintype.card_finset_len]

lemma count_true_cons {m : ℕ} (w : Fin m → Bool) :
    (Finset.univ.filter (fun i : Fin (m + 1) => (Fin.cons true w : Fin (m+1) → Bool) i = true)).card =
      1 + (Finset.univ.filter (fun i => w i = true)).card := by
  simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [Fin.sum_univ_succ]
  simp

abbrev BasedWords (m k : ℕ) :=
  {w : BoolWords (Fin (m + 1)) (k + 1) // w.val 0 = true}

def basedWordsEquiv (m k : ℕ) : BasedWords m k ≃ BoolWords (Fin m) k where
  toFun w := ⟨Fin.tail w.val.val, by
    have he : w.val.val = Fin.cons true (Fin.tail w.val.val) := by
      simpa only [w.property] using (Fin.cons_self_tail w.val.val).symm
    have hc := w.val.property
    rw [he, count_true_cons] at hc
    omega⟩
  invFun w := ⟨⟨Fin.cons true w.val, by rw [count_true_cons, w.property]; omega⟩, by simp⟩
  left_inv w := by
    apply Subtype.ext
    apply Subtype.ext
    change Fin.cons true (Fin.tail w.val.val) = w.val.val
    simpa only [w.property] using (Fin.cons_self_tail w.val.val)
  right_inv w := by
    apply Subtype.ext
    simp

lemma card_basedWords (m k : ℕ) :
    Nat.card (BasedWords m k) = Nat.choose m k := by
  rw [Nat.card_congr (basedWordsEquiv m k), card_boolWords]
  simp

/-- The outer base is fixed, including when there are no inner bases. -/
theorem ring_first_base_card (j l : ℕ) (hj : 0 < j) :
    Nat.card {w : RingWord j l // ∀ i : Fin (j+l), i.val = 0 → w.val i = true} =
      Nat.choose (j+l-1) l := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hj)
  have he : k.succ + l = (k+l)+1 := by omega
  change Nat.card {w : BoolWords (Fin (k.succ+l)) (k+1) //
      ∀ i : Fin (k.succ+l), i.val = 0 → w.val i = true} = _
  rw [he]
  have hp (w : BoolWords (Fin (k+l+1)) (k+1)) :
      (∀ i : Fin (k+l+1), i.val = 0 → w.val i = true) ↔ w.val 0 = true := by
    constructor
    · intro h; exact h 0 rfl
    · intro h i hi
      have : i = 0 := Fin.ext hi
      simpa [this] using h
  simp_rw [hp]
  change Nat.card (BasedWords (k+l) k) = _
  rw [card_basedWords]
  simpa using (Nat.choose_symm_add : (k+l).choose k = (k+l).choose l)

#print axioms ring_first_base_card
end CriticalFK.P73
