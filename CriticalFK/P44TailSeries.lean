import CriticalFK.S01StatementsCylinder
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P44
open S01

/-- Fractional powers are subadditive for countable nonnegative sums. -/
theorem rpow_tsum_le (D : ℕ → ℝ≥0∞) {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) :
    (∑' j, D j) ^ s ≤ ∑' j, D j ^ s := by
  have hf : ∀ n, (∑ j ∈ Finset.range n, D j) ^ s ≤ ∑ j ∈ Finset.range n, D j ^ s := by
    intro n
    induction n with
    | zero => simp [ENNReal.zero_rpow_of_pos hs]
    | succ n ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      exact (ENNReal.rpow_add_le_add_rpow _ _ hs.le hs1).trans (add_le_add ih le_rfl)
  exact le_of_tendsto' ((ENNReal.continuous_rpow_const.tendsto _).comp
    (ENNReal.tendsto_nat_tsum D)) fun n => (hf n).trans (ENNReal.sum_le_tsum _)

/-- The quantitative integral test for the Brownian decay exponent. -/
theorem decay_series {N : ℕ} (hN : 1 ≤ N) :
    ∑' j : ℕ, ENNReal.ofReal ((1 + ((j + N : ℕ) : ℝ)) ^ (-3 / 2 : ℝ)) ≤
      ENNReal.ofReal (2 * (N : ℝ) ^ (-1 / 2 : ℝ)) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (Nat.zero_lt_of_lt hN)
  have ha : AntitoneOn (fun x : ℝ => x ^ (-3 / 2 : ℝ)) (Ici (N : ℝ)) := by
    intro x hx y hy hxy
    exact Real.rpow_le_rpow_of_nonpos (hN0.trans_le hx) hxy (by norm_num)
  have hi := integrableOn_Ioi_rpow_of_lt (by norm_num : (-3 / 2 : ℝ) < -1) hN0
  have hsum := ha.tsum_comp_add_le_integral N hi
    (fun t ht => Real.rpow_nonneg (hN0.trans ht).le _)
  have he : (fun j : ℕ => (1 + ((j + N : ℕ) : ℝ)) ^ (-3 / 2 : ℝ)) =
      (fun j : ℕ => ((j + N + 1 : ℕ) : ℝ) ^ (-3 / 2 : ℝ)) := by
    funext j
    congr 1
    push_cast
    ring
  have hsm : Summable (fun j : ℕ => (1 + ((j + N : ℕ) : ℝ)) ^ (-3 / 2 : ℝ)) := by
    rw [he]
    have h := (summable_nat_add_iff (N + 1)).2
      (Real.summable_nat_rpow.2 (by norm_num : (-3 / 2 : ℝ) < -1))
    exact h.congr fun j => by rw [Nat.add_assoc]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hsm, he]
  apply ENNReal.ofReal_le_ofReal
  refine hsum.trans_eq ?_
  rw [integral_Ioi_rpow_of_lt (by norm_num : (-3 / 2 : ℝ) < -1) hN0]
  norm_num
  ring

/-- A logarithmic tail is covered by the two families of unit slabs. -/
theorem tail_cover (K : ℝ) : cylinderTail K ⊆
    (⋃ j : ℕ, cylinderSlab (j + ⌊K⌋₊ : ℕ) ((j + ⌊K⌋₊ : ℕ) + 1)) ∪
    (⋃ j : ℕ, cylinderSlab (-((j + ⌊K⌋₊ : ℕ) : ℝ) - 1) (-((j + ⌊K⌋₊ : ℕ) : ℝ))) := by
  intro z hz
  have hn : ⌊K⌋₊ ≤ ⌊|Real.log ‖z‖|⌋₊ := Nat.floor_mono hz.2.le
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hn
  have h1 := Nat.floor_le (abs_nonneg (Real.log ‖z‖))
  have h2 := Nat.lt_floor_add_one |Real.log ‖z‖|
  rw [hj, Nat.add_comm] at h1 h2
  by_cases h : 0 ≤ Real.log ‖z‖
  · left
    refine mem_iUnion.2 ⟨j, hz.1, ?_, ?_⟩
    · simpa [abs_of_nonneg h] using h1
    · simpa [abs_of_nonneg h] using h2.le
  · right
    refine mem_iUnion.2 ⟨j, hz.1, ?_, ?_⟩ <;>
      rw [abs_of_neg (lt_of_not_ge h)] at h1 h2 <;> linarith

theorem measurableSet_slab (u v : ℝ) : MeasurableSet (cylinderSlab u v) :=
  (measurableSet_singleton (0 : ℂ)).compl.inter (measurable_norm.log measurableSet_Icc)

end CriticalFK.P44
