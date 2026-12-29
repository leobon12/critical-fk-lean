import CriticalFK.S03StatementsLeading
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Growth of the partition function, and the iteration of the one-edge inequality. -/
noncomputable section
open Filter
open scoped Topology
namespace CriticalFK.P388
open S03

/-- From (3.1): adding `j` edges costs at most `4 * 32 ^ j`, for all `j`. -/
theorem Z_growth (h : S03.E3_1a) : ∃ n₀ : ℕ, 2 ≤ n₀ ∧ ∀ n ≥ n₀, 0 < Z n ∧ ∀ j,
    Z (n + j) ≤ 4 * 32 ^ j * Z n := by
  have h1 := (h.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))).and
    (h.eventually (gt_mem_nhds (by norm_num : (1 : ℝ) < 2)))
  obtain ⟨m, hm⟩ := eventually_atTop.1 h1
  have hX : X ^ 2 = 1 / 32 := by
    unfold X; rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hZ : ∀ n, normalizedZ n = (1 / 32) ^ n * Z n := fun n => by
    unfold normalizedZ; rw [pow_mul, hX]
  have hw : ∀ n : ℕ, 2 ≤ n → 0 < (n : ℝ) ^ 2 * Real.log n ^ 2 := fun n hn => by
    have h2 : (1 : ℝ) < n := by exact_mod_cast hn
    have := Real.log_pos h2
    positivity
  refine ⟨max m 2, le_max_right _ _, fun n hn => ?_⟩
  have hn2 : 2 ≤ n := (le_max_right _ _).trans hn
  have a1 := (hm n ((le_max_left _ _).trans hn)).1
  have hπ : 0 < 8 * Real.pi ^ 2 := by positivity
  rw [hZ, lt_div_iff₀ hπ] at a1
  have hpos : 0 < (1 / 32 : ℝ) ^ n := by positivity
  have hZn : 0 < Z n := by
    by_contra hneg
    have h3 : (1 / 32 : ℝ) ^ n * Z n * n ^ 2 * Real.log n ^ 2 ≤ 0 := by
      rw [mul_assoc]
      exact mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos hpos.le (not_lt.1 hneg)) (hw n hn2).le
    linarith
  refine ⟨hZn, fun j => ?_⟩
  have a2 := (hm (n + j) ((le_max_left _ _).trans (hn.trans (Nat.le_add_right _ _)))).2
  rw [hZ, div_lt_iff₀ hπ, mul_assoc] at a2
  rw [mul_assoc] at a1
  have hle : (n : ℝ) ^ 2 * Real.log n ^ 2 ≤
      ((n + j : ℕ) : ℝ) ^ 2 * Real.log ((n + j : ℕ) : ℝ) ^ 2 := by
    have h2 : (1 : ℝ) < n := by exact_mod_cast hn2
    have h3 : (n : ℝ) ≤ ((n + j : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right n j
    have h4 := Real.log_nonneg h2.le
    have h5 := Real.log_le_log (by linarith) h3
    gcongr
  have hZj : 0 ≤ Z (n + j) := by
    unfold Z; split_ifs
    · exact Nat.cast_nonneg _
    · exact le_rfl
  have h6 : (1 / 32 : ℝ) ^ (n + j) * Z (n + j) * (n ^ 2 * Real.log n ^ 2) <
      4 * ((1 / 32 : ℝ) ^ n * Z n) * (n ^ 2 * Real.log n ^ 2) := by
    have := mul_le_mul_of_nonneg_left hle
      (by positivity : 0 ≤ (1 / 32 : ℝ) ^ (n + j) * Z (n + j))
    linarith
  have h7 := lt_of_mul_lt_mul_right h6 (hw n hn2).le
  rw [pow_add] at h7
  have h8 : (1 / 32 : ℝ) ^ j * Z (n + j) < 4 * Z n := by
    have : (1 / 32 : ℝ) ^ n * ((1 / 32 : ℝ) ^ j * Z (n + j)) < (1 / 32 : ℝ) ^ n * (4 * Z n) := by
      linarith
    exact lt_of_mul_lt_mul_left this hpos.le
  have h9 : (32 : ℝ) ^ j * (1 / 32) ^ j = 1 := by rw [← mul_pow]; norm_num
  calc Z (n + j) = 32 ^ j * ((1 / 32) ^ j * Z (n + j)) := by rw [← mul_assoc, h9, one_mul]
    _ ≤ 32 ^ j * (4 * Z n) := by gcongr
    _ = _ := by ring

/-- Iteration of the one-edge inequality at the base `65 / 64`. -/
theorem iterate_bound (S W : ℕ → ℝ) (n m : ℕ) (hW : 0 ≤ W 0)
    (h1 : ∀ j, S j ≤ 65 / 64 * W j + 1 / 65 * S (j + 1))
    (h2 : ∀ j, W j ≤ 4 * 32 ^ j * W 0)
    (h3 : ∀ j, S j ≤ (65 / 64) ^ (2 * (n + j) + m) * W j) : S 0 ≤ 16 * W 0 := by
  have step : ∀ J, S 0 ≤ (∑ j ∈ Finset.range J, 65 / 16 * W 0 * (32 / 65) ^ j) +
      (1 / 65) ^ J * S J := by
    intro J
    induction J with
    | zero => simp
    | succ J ih =>
      rw [Finset.sum_range_succ]
      have e1 := mul_le_mul_of_nonneg_left (h1 J) (by positivity : (0 : ℝ) ≤ (1 / 65) ^ J)
      have e2 := mul_le_mul_of_nonneg_left (h2 J)
        (by positivity : (0 : ℝ) ≤ (1 / 65) ^ J * (65 / 64))
      have e3 : (32 / 65 : ℝ) ^ J = (1 / 65) ^ J * 32 ^ J := by rw [← mul_pow]; norm_num
      rw [e3, pow_succ]
      linarith
  have hsum : ∀ J, ∑ j ∈ Finset.range J, 65 / 16 * W 0 * (32 / 65 : ℝ) ^ j ≤ 16 * W 0 := by
    intro J
    rw [← Finset.mul_sum]
    have h4 : ∑ j ∈ Finset.range J, (32 / 65 : ℝ) ^ j ≤ 65 / 33 := by
      have := geom_sum_mul (32 / 65 : ℝ) J
      have h5 : (0 : ℝ) ≤ (32 / 65) ^ J := by positivity
      linarith
    calc 65 / 16 * W 0 * ∑ j ∈ Finset.range J, (32 / 65 : ℝ) ^ j ≤ 65 / 16 * W 0 * (65 / 33) := by
          gcongr
      _ ≤ _ := by linarith
  have hJ : ∀ J, S 0 ≤ 16 * W 0 + (65 / 64) ^ (2 * n + m) * (4 * W 0) * (65 / 128) ^ J := by
    intro J
    refine (step J).trans (add_le_add (hsum J) ?_)
    have e1 := (h3 J).trans (mul_le_mul_of_nonneg_left (h2 J) (by positivity))
    refine (mul_le_mul_of_nonneg_left e1 (by positivity)).trans (le_of_eq ?_)
    have e2 : (65 / 128 : ℝ) ^ J = (1 / 65) ^ J * ((65 / 64) ^ 2) ^ J * 32 ^ J := by
      rw [← mul_pow, ← mul_pow]; norm_num
    rw [e2, show 2 * (n + J) + m = (2 * n + m) + 2 * J by ring, pow_add, pow_mul]
    ring
  have lim : Tendsto (fun J : ℕ => 16 * W 0 + (65 / 64) ^ (2 * n + m) * (4 * W 0) *
      (65 / 128 : ℝ) ^ J) atTop (𝓝 (16 * W 0 + (65 / 64) ^ (2 * n + m) * (4 * W 0) * 0)) :=
    ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul _).const_add _
  have := ge_of_tendsto' lim hJ
  simpa using this
end CriticalFK.P388
