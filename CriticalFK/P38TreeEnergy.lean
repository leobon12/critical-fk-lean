import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Data.List.TakeDrop

/-! A nonnegative energy budget on a countably branching tree. Keeping
the terminal energy gives a summable total mass over all generations. -/

noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped ENNReal Classical

namespace CriticalFK.P38

abbrev TreeLevel (n : ℕ) := {s : List ℕ // s.length = n}

def treeLevelSuccEquiv (n : ℕ) : TreeLevel n × ℕ ≃ TreeLevel (n + 1) where
  toFun p := ⟨p.2 :: p.1.1, by simp [p.1.2]⟩
  invFun s := (⟨s.1.tail, by simpa using congrArg Nat.pred s.2⟩, s.1.headD 0)
  left_inv := by rintro ⟨⟨s, hs⟩, i⟩; rfl
  right_inv := by
    rintro ⟨s, hs⟩
    cases s with
    | nil => simp at hs
    | cons i s => rfl

def levelSum (w : List ℕ → ℝ≥0∞) (n : ℕ) : ℝ≥0∞ := ∑' s : TreeLevel n, w s.1

theorem levelSum_zero (w : List ℕ → ℝ≥0∞) : levelSum w 0 = w [] := by
  apply tsum_eq_single (⟨[], rfl⟩ : TreeLevel 0)
  intro s hs
  exact (hs (Subtype.ext (List.length_eq_zero_iff.1 s.2))).elim

theorem levelSum_succ (w : List ℕ → ℝ≥0∞) (n : ℕ) :
    levelSum w (n + 1) = ∑' s : TreeLevel n, ∑' i : ℕ, w (i :: s.1) := by
  rw [levelSum, ← (treeLevelSuccEquiv n).tsum_eq]
  change (∑' p : TreeLevel n × ℕ, w (p.2 :: p.1.1)) = _
  exact ENNReal.tsum_prod (f := fun (s : TreeLevel n) (i : ℕ) => w (i :: s.1))

theorem level_energy_drift {e m : List ℕ → ℝ≥0∞}
    (h : ∀ s, (∑' i, (e (i :: s) + m (i :: s))) ≤ e s) (n : ℕ) :
    levelSum e (n + 1) + levelSum m (n + 1) ≤ levelSum e n := by
  rw [levelSum_succ, levelSum_succ, ← ENNReal.tsum_add]
  apply ENNReal.tsum_le_tsum
  intro s
  rw [← ENNReal.tsum_add]
  exact h s.1

theorem tree_energy_budget {e m : List ℕ → ℝ≥0∞}
    (h : ∀ s, (∑' i, (e (i :: s) + m (i :: s))) ≤ e s) (n : ℕ) :
    (∑ k ∈ Finset.range n, levelSum m (k + 1)) + levelSum e n ≤ e [] := by
  induction n with
  | zero => simp [levelSum_zero]
  | succ n ih =>
    rw [Finset.sum_range_succ]
    calc
      _ = (∑ k ∈ Finset.range n, levelSum m (k + 1)) +
          (levelSum e (n + 1) + levelSum m (n + 1)) := by ac_rfl
      _ ≤ (∑ k ∈ Finset.range n, levelSum m (k + 1)) + levelSum e n :=
        add_le_add le_rfl (level_energy_drift h n)
      _ ≤ _ := ih

theorem tsum_level_mass_le_root_energy {e m : List ℕ → ℝ≥0∞}
    (h : ∀ s, (∑' i, (e (i :: s) + m (i :: s))) ≤ e s) :
    (∑' n, levelSum m (n + 1)) ≤ e [] := by
  rw [ENNReal.tsum_eq_iSup_nat]
  exact iSup_le fun n => (le_add_right le_rfl).trans (tree_energy_budget h n)

theorem tendsto_level_mass_zero {e m : List ℕ → ℝ≥0∞}
    (h : ∀ s, (∑' i, (e (i :: s) + m (i :: s))) ≤ e s) (he : e [] ≠ ∞) :
    Tendsto (fun n => levelSum m (n + 1)) atTop (𝓝 0) :=
  ENNReal.tendsto_atTop_zero_of_tsum_ne_top (ne_top_of_le_ne_top he
    (tsum_level_mass_le_root_energy h))

#print axioms tendsto_level_mass_zero

end CriticalFK.P38
