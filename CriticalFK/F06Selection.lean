import CriticalFK.F06Definitions
import Mathlib.Data.Nat.Find
import Mathlib.Algebra.Order.Archimedean.Basic

/-! # The diagonal choice at the end of Lemma 5.15 -/

namespace CriticalFK.F06

/-- Eventual approximation at every fixed accuracy gives a single approximating sequence.
The nonempty hypotheses provide the finitely many initial homeomorphisms as well. -/
theorem select_near_homeomorphisms {X : ℕ → Type*} [∀ n, TopologicalSpace (X n)]
    {Y : Type*} [MetricSpace Y] (G : ∀ n, X n → Y)
    (hne : ∀ n, Nonempty (X n ≃ₜ Y))
    (happrox : ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∃ H : X n ≃ₜ Y,
      ∀ x, dist (H x) (G n x) < ε) :
    ∃ H : ∀ n, X n ≃ₜ Y, UniformlyNear (fun n x => H n x) G := by
  classical
  have h : ∀ k : ℕ, ∃ N : ℕ, ∀ n ≥ N, ∃ H : X n ≃ₜ Y,
      ∀ x, dist (H x) (G n x) < 1 / ((k : ℝ) + 1) :=
    fun k => happrox _ (by positivity)
  choose N hN using h
  let k (n : ℕ) := Nat.findGreatest (fun j => N j ≤ n) n
  have hk : ∀ n, N 0 ≤ n → N (k n) ≤ n :=
    fun n hn => Nat.findGreatest_spec (P := fun j => N j ≤ n) (Nat.zero_le n) hn
  let H (n : ℕ) : X n ≃ₜ Y :=
    if hn : N 0 ≤ n then (hN (k n) n (hk n hn)).choose else (hne n).some
  refine ⟨H, fun ε hε => ?_⟩
  obtain ⟨j, hj⟩ := exists_nat_one_div_lt hε
  refine ⟨max (N 0) (max (N j) j), fun n hn x => ?_⟩
  have hn₀ : N 0 ≤ n := (le_max_left _ _).trans hn
  have hnj : N j ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
  have hjn : j ≤ n := (le_max_right _ _).trans ((le_max_right _ _).trans hn)
  have hjk : j ≤ k n := Nat.le_findGreatest hjn hnj
  have hbound : dist (H n x) (G n x) < 1 / ((k n : ℝ) + 1) := by
    simpa only [H, dite_eq_left hn₀] using (hN (k n) n (hk n hn₀)).choose_spec x
  refine (hbound.trans_le ?_).trans hj
  apply one_div_le_one_div_of_le (by positivity)
  exact_mod_cast Nat.add_le_add_right hjk 1

end CriticalFK.F06
