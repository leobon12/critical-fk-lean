import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic

/-! Finite-interval absorption for the one-point label chain. The proof
uses a quadratic potential; no invariance principle or independence of
labels attached to distinct loops is needed. -/

noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped BigOperators

namespace CriticalFK.P38

def heightSurvival (B g : ℝ) : ℕ → ℝ → ℝ
  | 0, c => if |c| < B then 1 else 0
  | n + 1, c => if |c| < B then
      (heightSurvival B g n (c - g) + heightSurvival B g n (c + g)) / 2 else 0

theorem heightSurvival_nonneg (B g c : ℝ) (n : ℕ) :
    0 ≤ heightSurvival B g n c := by
  induction n generalizing c with
  | zero => unfold heightSurvival; split_ifs <;> positivity
  | succ n ih =>
    simp only [heightSurvival]
    split_ifs
    · exact div_nonneg (add_nonneg (ih _) (ih _)) (by norm_num)
    · exact le_rfl

theorem heightSurvival_le_one (B g c : ℝ) (n : ℕ) :
    heightSurvival B g n c ≤ 1 := by
  induction n generalizing c with
  | zero => unfold heightSurvival; split_ifs <;> norm_num
  | succ n ih =>
    simp only [heightSurvival]
    split_ifs
    · linarith [ih (c - g), ih (c + g)]
    · norm_num

theorem heightSurvival_of_outside {B g c : ℝ} (hc : ¬ |c| < B) (n : ℕ) :
    heightSurvival B g n c = 0 := by
  cases n <;> simp only [heightSurvival, ite_eq_right hc]

def heightPotential (B g c : ℝ) : ℝ :=
  if |c| < B then ((B + g) ^ 2 - c ^ 2) / g ^ 2 else 0

theorem heightPotential_nonneg {B g : ℝ} (hB : 0 < B) (hg : 0 < g) (c : ℝ) :
    0 ≤ heightPotential B g c := by
  unfold heightPotential
  split_ifs with hc
  · have hc' := abs_lt.1 hc
    have hs : c ^ 2 ≤ B ^ 2 := by nlinarith [sq_nonneg (B - c), sq_nonneg (B + c)]
    exact div_nonneg (by nlinarith) (sq_nonneg _)
  · exact le_rfl

theorem heightPotential_step {B g c : ℝ} (hB : 0 < B) (hg : 0 < g)
    (hc : |c| < B) :
    1 + (heightPotential B g (c - g) + heightPotential B g (c + g)) / 2 ≤
      heightPotential B g c := by
  have hcg := abs_lt.1 hc
  have hs : ∀ d : ℝ, |d| ≤ B + g →
      heightPotential B g d ≤ ((B + g) ^ 2 - d ^ 2) / g ^ 2 := by
    intro d hd
    unfold heightPotential
    split_ifs
    · exact le_rfl
    · apply div_nonneg
      · have hd' := abs_le.1 hd
        nlinarith [sq_nonneg (B + g - d), sq_nonneg (B + g + d)]
      · exact sq_nonneg _
  have hm := hs (c - g) (abs_le.2 ⟨by linarith, by linarith⟩)
  have hp := hs (c + g) (abs_le.2 ⟨by linarith, by linarith⟩)
  rw [show heightPotential B g c = ((B + g) ^ 2 - c ^ 2) / g ^ 2 from
    ite_eq_left hc]
  calc
    _ ≤ 1 + (((B + g) ^ 2 - (c - g) ^ 2) / g ^ 2 +
        ((B + g) ^ 2 - (c + g) ^ 2) / g ^ 2) / 2 := by linarith
    _ = _ := by field_simp [hg.ne']; ring

theorem heightSurvival_sum_le {B g : ℝ} (hB : 0 < B) (hg : 0 < g)
    (n : ℕ) (c : ℝ) :
    ∑ k ∈ Finset.range n, heightSurvival B g k c ≤ heightPotential B g c := by
  induction n generalizing c with
  | zero => simpa using heightPotential_nonneg hB hg c
  | succ n ih =>
    by_cases hc : |c| < B
    · rw [Finset.sum_range_succ']
      simp only [heightSurvival, ite_eq_left hc]
      rw [← Finset.sum_div, Finset.sum_add_distrib, add_comm _ 1]
      exact (by linarith [ih (c - g), ih (c + g)] :
        1 + ((∑ k ∈ Finset.range n, heightSurvival B g k (c - g)) +
          ∑ k ∈ Finset.range n, heightSurvival B g k (c + g)) / 2 ≤
          1 + (heightPotential B g (c - g) + heightPotential B g (c + g)) / 2).trans
        (heightPotential_step hB hg hc)
    · simp only [heightSurvival_of_outside hc, Finset.sum_const_zero,
        heightPotential, ite_eq_right hc, le_refl]

theorem heightSurvival_tendsto_zero {B g : ℝ} (hB : 0 < B) (hg : 0 < g) (c : ℝ) :
    Tendsto (fun n => heightSurvival B g n c) atTop (𝓝 0) :=
  (summable_of_sum_range_le (fun n => heightSurvival_nonneg B g c n)
    (fun n => heightSurvival_sum_le hB hg n c)).tendsto_atTop_zero

#print axioms heightSurvival_tendsto_zero

end CriticalFK.P38
