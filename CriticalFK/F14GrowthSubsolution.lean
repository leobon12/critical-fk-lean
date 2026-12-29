import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

namespace CriticalFK.F14

/-- A bounded bump turns a lower bound on the detached source and an additive
retained-kernel error into a quantitative stopped occupation estimate. -/
lemma stopped_source_lower_bound {ι κ : Type*} (active : ι → Prop) [DecidablePred active]
    (A : ι → κ → ℝ) (next : ι → κ → ι) (B H g : ι → ℝ) (R : ℕ → ι → ℝ)
    (hA : ∀ s q, 0 ≤ A s q) (hH : ∀ s, 0 ≤ H s ∧ H s ≤ 1)
    (hg : ∀ s, 0 ≤ g s) (hout : ∀ s, ¬ active s → H s = 0)
    (hzero : ∀ s, R 0 s = g s)
    (hstep : ∀ t s, R (t + 1) s = if active s then B s + ∑' q, A s q * R t (next s q) else g s)
    (hs : ∀ t s, active s → Summable (fun q => A s q * R t (next s q)))
    (hHs : ∀ s, active s → Summable (fun q => A s q * H (next s q)))
    {b δ : ℝ} (hb : 0 ≤ b) (hδ : 0 ≤ δ)
    (hsource : ∀ s, active s → b ≤ B s)
    (hbump : ∀ s, active s → H s ≤ (∑' q, A s q * H (next s q)) + δ)
    (L : ℕ) (hL : (L : ℝ) * δ ≤ 1) :
    ∀ t s, b / 2 * (min t L : ℕ) * H s ≤ R t s := by
  classical
  intro t
  induction t with
  | zero => intro s; simpa [hzero] using hg s
  | succ t ih =>
    intro s
    rw [hstep]
    by_cases ha : active s
    · rw [if_pos ha]
      let a : ℝ := b / 2 * (min t L : ℕ)
      let a' : ℝ := b / 2 * (min (t + 1) L : ℕ)
      have hapos : 0 ≤ a := by dsimp [a]; positivity
      have had : a * δ ≤ b / 2 := by
        have hmin : ((min t L : ℕ) : ℝ) ≤ L := by exact_mod_cast min_le_right t L
        have hmul := mul_le_mul_of_nonneg_right hmin hδ
        have ht : ((min t L : ℕ) : ℝ) * δ ≤ 1 := hmul.trans hL
        have hh := mul_le_mul_of_nonneg_left ht (show 0 ≤ b / 2 by positivity)
        simpa only [a, mul_assoc, mul_one] using hh
      have hdiff : a' ≤ a + b / 2 := by
        have hm : min (t + 1) L ≤ min t L + 1 := by omega
        have hr : ((min (t + 1) L : ℕ) : ℝ) ≤ (min t L : ℕ) + 1 := by exact_mod_cast hm
        have hh := mul_le_mul_of_nonneg_left hr (show 0 ≤ b / 2 by positivity)
        dsimp [a', a]
        nlinarith
      have hsum : a * (∑' q, A s q * H (next s q)) ≤ ∑' q, A s q * R t (next s q) := by
        rw [← tsum_mul_left]
        apply ((hHs s ha).mul_left a).tsum_le_tsum _ (hs t s ha)
        intro q
        have hh := mul_le_mul_of_nonneg_left (ih (next s q)) (hA s q)
        simpa only [a, mul_left_comm (A s q), mul_assoc] using hh
      have hbu := mul_le_mul_of_nonneg_left (hbump s ha) hapos
      have hh : a' * H s ≤ a * H s + b / 2 := by
        have hm := mul_le_mul_of_nonneg_right hdiff (hH s).1
        have hu := mul_le_mul_of_nonneg_left (hH s).2 (show 0 ≤ b / 2 by positivity)
        nlinarith
      change a' * H s ≤ _
      nlinarith [hsource s ha]
    · rw [if_neg ha, hout s ha, mul_zero]
      exact hg s

end CriticalFK.F14
