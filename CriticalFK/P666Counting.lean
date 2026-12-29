import CriticalFK.P666ScaleCore
import Mathlib.Order.Interval.Finset.Nat

noncomputable section
open scoped BigOperators Classical
namespace CriticalFK.P666

/-- Cardinality in a real interval, with just one lattice-spacing error. -/
lemma lattice_card (S : Finset ℕ) {g A B : ℝ} (hg : 0 < g) (hAB : A ≤ B)
    (hS : ∀ j ∈ S, A ≤ g * j ∧ g * j ≤ B) :
    g * S.card ≤ B - A + g := by
  by_cases hs : S.Nonempty
  · let l := S.min' hs
    let u := S.max' hs
    have hl : l ∈ S := S.min'_mem hs
    have hu : u ∈ S := S.max'_mem hs
    have hlu : l ≤ u := S.min'_le _ hu
    have hc : S.card ≤ u + 1 - l := by
      have hsub : S ⊆ Finset.Icc l u := fun j hj =>
        Finset.mem_Icc.2 ⟨S.min'_le _ hj, S.le_max' _ hj⟩
      simpa only [Nat.card_Icc] using Finset.card_le_card hsub
    have hc' : (S.card : ℝ) ≤ (u : ℝ) + 1 - l := by
      have hc' : (S.card : ℝ) ≤ (u + 1 - l : ℕ) := by exact_mod_cast hc
      simpa only [Nat.cast_sub (show l ≤ u + 1 by omega), Nat.cast_add, Nat.cast_one] using hc'
    have h1 := mul_le_mul_of_nonneg_left hc' hg.le
    have h2 := hS l hl
    have h3 := hS u hu
    nlinarith
  · have h0 : S = ∅ := Finset.not_nonempty_iff_eq_empty.1 hs
    simp only [h0, Finset.card_empty, Nat.cast_zero, mul_zero]
    linarith

/-- Swap the finite level count with the finite row count. -/
lemma sum_filter_card {α : Type*} [Fintype α] (levels : Finset ℕ)
    (p : ℕ → α → Prop) [DecidableRel p] :
    (∑ j ∈ levels, ((Finset.univ.filter (p j)).card : ℝ)) =
      ∑ e : α, ((levels.filter fun j => p j e).card : ℝ) := by
  simp only [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one,
    Finset.sum_filter]
  exact Finset.sum_comm

end CriticalFK.P666
