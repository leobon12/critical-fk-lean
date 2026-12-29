import Mathlib.Tactic

/-! P1649: arithmetic of the places of a rim: six classes, each class in front of or behind each other class. -/
namespace CriticalFK.P1649

/-- Six classes of places: target, source, and the two sides, each before and behind the target. -/
def Num (c : Fin 6) (R T S a b g y : ℤ) : Prop :=
  match c with
  | 0 => y = T
  | 1 => y = S
  | 2 => 0 ≤ g ∧ g < a ∧ g + y + 1 = T
  | 3 => 0 ≤ g ∧ g < a ∧ g + y + 1 = R + T
  | 4 => 0 ≤ g ∧ g < b ∧ y = T + 1 + g
  | 5 => 0 ≤ g ∧ g < b ∧ y + R = T + 1 + g

/-- Different classes stand in a fixed order, which depends only on the order of source and target. -/
theorem num_order (c c' : Fin 6) (hc : c ≠ c') (o : Prop) (ho : o ∨ ¬ o) : ∃ e : Bool, ∀ R T S a b g y g' y' : ℤ, (S < T ↔ o) → 0 ≤ S → S < R → 0 < T → T < R → R = a + b + 2 →
    (S + a + 1 = T ∨ S + a + 1 = T + R) → 0 ≤ a → 0 ≤ b → 0 ≤ y → y ≤ R → 0 ≤ y' → y' ≤ R → Num c R T S a b g y → Num c' R T S a b g' y' →
    (y < y' ↔ e = true) := by
  rcases ho with ho | ho <;> fin_cases c <;> fin_cases c' <;> simp only [ne_eq, not_true_eq_false, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hc
  all_goals
    first
      | (refine ⟨true, ?_⟩; intro R T S a b g y g' y' h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14
         simp only [ho, iff_true, iff_false] at h0; simp only [Num] at h13 h14; simp only [iff_true]; omega)
      | (refine ⟨false, ?_⟩; intro R T S a b g y g' y' h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14
         simp only [ho, iff_true, iff_false] at h0; simp only [Num] at h13 h14; simp only [Bool.false_eq_true, iff_false]; omega)

end CriticalFK.P1649
