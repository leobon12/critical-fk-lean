import CriticalFK.F10Definitions
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Data.Fin.Tuple.Basic

/-! Exact countable-product algebra for the smoothing chunks. -/
noncomputable section
open scoped ENNReal BigOperators
namespace CriticalFK.F10

/-- Tonelli factorization, including zero and infinite weights. -/
theorem tsum_prod_fin (d : ℕ) (A : Fin d → Type*)
    (f : (i : Fin d) → A i → ℝ≥0∞) :
    (∑' v : (i : Fin d) → A i, ∏ i, f i (v i)) = ∏ i, ∑' a, f i a := by
  classical
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← (Fin.consEquiv A).tsum_eq]
    simp only [Fin.prod_univ_succ, Fin.consEquiv_apply, Fin.cons_zero, Fin.cons_succ]
    rw [ENNReal.tsum_prod']
    simp_rw [ENNReal.tsum_mul_left]
    rw [ENNReal.tsum_mul_right, ih]

/-- The separate thinned columns really give the product in (11.12). -/
theorem columnsMass_eq_prod {d : ℕ} (s n : Fin d → ℕ)
    (y : Fin d → ℤ) (k : Fin d → ℕ) :
    columnsMass s n y k = ∏ i, chunkMass (s i) (n i) (y i) (k i) := by
  classical
  unfold columnsMass chunkMass wordMass
  rw [← tsum_prod_fin]
  apply tsum_congr
  intro v
  by_cases h : ∀ i, partialSum (v i) (n i) = y i ∧
      InRangeBin (chunkScale (s i)) (oscillation (v i)) (k i)
  · simp [h]
  · rw [if_neg h]
    obtain ⟨i, hi⟩ := not_forall.mp h
    symm
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    exact if_neg hi

/-- Any coordinatewise estimate multiplies with no loss beyond one constant
per column. No independence hypothesis is hidden here: the joint sample weight
was defined explicitly as the product of the increment weights. -/
theorem columnsMass_le_prod {d : ℕ} (s n : Fin d → ℕ)
    (y : Fin d → ℤ) (k : Fin d → ℕ) (b : Fin d → ℝ≥0∞)
    (hb : ∀ i, chunkMass (s i) (n i) (y i) (k i) ≤ b i) :
    columnsMass s n y k ≤ ∏ i, b i := by
  rw [columnsMass_eq_prod]
  exact Finset.prod_le_prod' fun i _ => hb i

/-- Normalized increment weights give normalized finite-word weights. -/
theorem wordWeight_sum (q : ℤ → ℝ≥0∞) (hq : (∑' z, q z) = 1) (n : ℕ) :
    (∑' v : Fin n → ℤ, wordWeight q v) = 1 := by
  unfold wordWeight
  rw [tsum_prod_fin]
  simp [hq]

/-- Monotonicity holds even before normalization has been established. -/
theorem wordMass_mono (q : ℤ → ℝ≥0∞) (n : ℕ)
    (E F : (Fin n → ℤ) → Prop) (hEF : ∀ v, E v → F v) :
    wordMass q n E ≤ wordMass q n F := by
  classical
  apply ENNReal.tsum_le_tsum
  intro v
  by_cases h : E v
  · simp [h, hEF v h]
  · simp [h]

theorem wordMass_le_one (q : ℤ → ℝ≥0∞) (hq : (∑' z, q z) = 1)
    (n : ℕ) (E : (Fin n → ℤ) → Prop) : wordMass q n E ≤ 1 := by
  classical
  calc
    wordMass q n E ≤ ∑' v : Fin n → ℤ, wordWeight q v := by
      apply ENNReal.tsum_le_tsum
      intro v
      split_ifs <;> simp
    _ = 1 := wordWeight_sum q hq n

#print axioms columnsMass_eq_prod
#print axioms columnsMass_le_prod
#print axioms wordWeight_sum
end CriticalFK.F10
