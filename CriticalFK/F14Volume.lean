import CriticalFK.F14Definitions
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

namespace CriticalFK.F14

theorem child_telescope (F : ℕ → ℝ) (p : ℕ) (w : Word) :
    ((children p w).map F).sum - F p = driftSum F p w := by
  induction w generalizing p with
  | nil => simp [children, driftSum]
  | cons a w ih =>
    simp only [children, List.map_cons, List.sum_cons, driftSum]
    rw [← ih]
    ring

theorem logarithmic_telescope (p : ℕ) (hp : 0 < p)
    (w : Word) (z : ℝ) (k : ℕ) :
    ((children p w).map (fun q => ratioMoment p q z k)).sum -
        (if k = 0 then 1 else 0) =
      driftSum (fun q => ratioMoment p q z k) p w := by
  have he : ratioMoment p p z k = (if k = 0 then 1 else 0) := by
    simp [ratioMoment, Nat.ne_of_gt hp, ne_of_gt (Nat.cast_pos.mpr hp : (0 : ℝ) < p),
      zero_pow_eq]
  simpa only [he] using child_telescope (fun q => ratioMoment p q z k) p w

theorem weight_telescopes (r : Step → ℝ) (f : ℕ → ℝ)
    (hf : ∀ s, f s ≠ 0) (p : ℕ) (w : Word) :
    transformedWeight r f p w = rawWeight r w *
      (f (endPerimeter p w) / f p) := by
  induction w generalizing p with
  | nil => simp [transformedWeight, rawWeight, endPerimeter, hf]
  | cons a w ih =>
    simp only [transformedWeight, rawWeight, List.map_cons, List.prod_cons,
      endPerimeter] at *
    rw [ih]
    field_simp [hf]

theorem word_domination (r : Step → ℝ) (f : ℕ → ℝ)
    (hf : ∀ s, f s ≠ 0) (hr : ∀ a, 0 ≤ r a)
    (p : ℕ) (w : Word) (C : ℝ)
    (hC : f (endPerimeter p w) / f p ≤ C) :
    transformedWeight r f p w ≤ C * rawWeight r w := by
  rw [weight_telescopes r f hf]
  have hn : 0 ≤ rawWeight r w := by
    apply List.prod_nonneg
    intro x hx
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx
    exact hr a
  simpa [mul_comm] using mul_le_mul_of_nonneg_left hC hn

theorem volume_substochastic (V : ℕ → ℝ) (offspring : ℕ → ℕ → ℝ)
    (p : ℕ) (hp : 0 < V p) (qs : Finset ℕ)
    (hadd : ∑ q ∈ qs, V q * offspring p q ≤ V p) :
    ∑ q ∈ qs, volumeKernel V offspring p q ≤ 1 := by
  simp only [volumeKernel, div_mul_eq_mul_div]
  rw [← Finset.sum_div]
  exact (div_le_one hp).mpr hadd

end CriticalFK.F14
