import CriticalFK.F11Definitions
import Mathlib.Tactic.Push

namespace CriticalFK.F11

open Filter

theorem no_first_failure (P : ℕ → ℕ → Prop)
    (initial : ∀ L, ∃ S, ∀ s ≥ S, ∀ l ≤ L, P s (s + l))
    (retest : ∀ s f : ℕ → ℕ, StrictMono s →
      (∀ n, s n ≤ f n) → Tendsto (fun n => f n - s n) atTop atTop →
      (∀ n j, s n ≤ j → j < f n → P (s n) j) → ∃ n, P (s n) (f n)) :
    ∃ S, ∀ s ≥ S, ∀ j ≥ s, P s j := by
  classical
  by_contra h
  push Not at h
  have hb : ∃ᶠ s in atTop, ∃ j ≥ s, ¬ P s j := by
    rw [frequently_atTop]
    intro S
    exact h S
  obtain ⟨s, hs, hfails⟩ := extraction_of_frequently_atTop hb
  let f : ℕ → ℕ := fun n => Nat.find (hfails n)
  have hf (n) : s n ≤ f n ∧ ¬ P (s n) (f n) := Nat.find_spec (hfails n)
  have hpre (n j) (hj : s n ≤ j) (hjf : j < f n) : P (s n) j := by
    by_contra hn
    exact (not_le_of_gt hjf) (Nat.find_min' (hfails n) ⟨hj, hn⟩)
  have hlong : Tendsto (fun n => f n - s n) atTop atTop := by
    apply tendsto_atTop.2
    intro L
    obtain ⟨S, hS⟩ := initial L
    filter_upwards [hs.tendsto_atTop (eventually_ge_atTop S)] with n hn
    have hgt : L < f n - s n := by
      by_contra hl
      have hh := hS (s n) hn (f n - s n) (by omega)
      rw [Nat.add_sub_of_le (hf n).1] at hh
      exact (hf n).2 hh
    exact hgt.le
  obtain ⟨n, hn⟩ := retest s f hs (fun n => (hf n).1) hlong hpre
  exact (hf n).2 hn

#print axioms no_first_failure

end CriticalFK.F11
