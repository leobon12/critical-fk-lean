import CriticalFK.S06StatementsEstimates
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! P123, U4.10-series: the logarithmically weighted ballot series. -/

noncomputable section
open Set Filter Topology Asymptotics
namespace CriticalFK.P123

theorem summable_log_weight {b : ℝ} (hb : 2 / 3 < b) (c : ℝ) :
    Summable fun n : ℕ => ((n : ℝ) + 1) ^ (-3 * b / 2) *
      (1 + Real.log (2 + ((n : ℝ) + 1))) ^ c := by
  set ε : ℝ := (3 * b / 2 - 1) / 2 with hε
  have he : 0 < ε := by rw [hε]; linarith
  have hs : Summable fun n : ℕ => ((n : ℝ) + 1) ^ (-(1 + ε)) := by
    have := (summable_nat_add_iff 1).2 (Real.summable_nat_rpow.2 (show -(1 + ε) < -1 by linarith))
    simpa using this
  have hx : Tendsto (fun n : ℕ => 2 + ((n : ℝ) + 1)) atTop atTop :=
    tendsto_atTop_add_const_left _ _ (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have h1 : (fun x : ℝ => 1 + Real.log x) =O[atTop] Real.log := by
    refine IsBigO.add ?_ (isBigO_refl _ _)
    exact (isLittleO_const_left.2 (Or.inr (tendsto_norm_atTop_atTop.comp Real.tendsto_log_atTop))).isBigO
  have h2 : (fun x : ℝ => (1 + Real.log x) ^ |c|) =O[atTop] fun x : ℝ => x ^ ε := by
    refine (h1.rpow (abs_nonneg c) ?_).trans (isLittleO_log_rpow_rpow_atTop |c| he).isBigO
    filter_upwards [eventually_ge_atTop 1] with x hx using Real.log_nonneg hx
  have h3 : (fun n : ℕ => (1 + Real.log (2 + ((n : ℝ) + 1))) ^ |c|) =O[atTop]
      fun n : ℕ => (2 + ((n : ℝ) + 1)) ^ ε := h2.comp_tendsto hx
  have h4 : (fun n : ℕ => (2 + ((n : ℝ) + 1)) ^ ε) =O[atTop] fun n : ℕ => ((n : ℝ) + 1) ^ ε := by
    refine IsBigO.of_bound (3 ^ ε) (Eventually.of_forall fun n => ?_)
    have hn : (0 : ℝ) ≤ n := n.cast_nonneg
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
      ← Real.mul_rpow (by norm_num) (by positivity)]
    exact Real.rpow_le_rpow (by positivity) (by linarith) he.le
  refine summable_of_isBigO_nat hs ?_
  have h5 : (fun n : ℕ => (1 + Real.log (2 + ((n : ℝ) + 1))) ^ c) =O[atTop]
      fun n : ℕ => ((n : ℝ) + 1) ^ ε := by
    refine IsBigO.trans (IsBigO.of_bound 1 (Eventually.of_forall fun n => ?_)) (h3.trans h4)
    have hn : (0 : ℝ) ≤ n := n.cast_nonneg
    have hl : 0 ≤ Real.log (2 + ((n : ℝ) + 1)) := Real.log_nonneg (by linarith)
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), one_mul]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (le_abs_self c)
  refine ((isBigO_refl (fun n : ℕ => ((n : ℝ) + 1) ^ (-3 * b / 2)) atTop).mul h5).congr_right fun n => ?_
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [← Real.rpow_add hn]
  congr 1
  rw [hε]; ring

/-- U4.10-series for every REAL exponent `c ≥ 0`. In the frozen statement `S06.U4_10_series` the
exponent `c` is elaborated as a natural number. -/
theorem series_real : ∀ b > (2/3 : ℝ), ∀ c : ℝ, 0 ≤ c → ∃ C > 0, ∀ y : ℝ, 1 ≤ y →
    Summable (fun n : ℕ => ((n : ℝ) + 1) ^ (-3*b/2) *
      (1 + y + Real.log (2 + ((n : ℝ) + 1))) ^ c) ∧
    (∑' n : ℕ, ((n : ℝ) + 1) ^ (-3*b/2) *
      (1 + y + Real.log (2 + ((n : ℝ) + 1))) ^ c) ≤ C * (1 + y)^c := by
  intro b hb c hc
  have hs := summable_log_weight hb c
  set f : ℕ → ℝ := fun n => ((n : ℝ) + 1) ^ (-3 * b / 2) *
    (1 + Real.log (2 + ((n : ℝ) + 1))) ^ c with hf
  have hf0 : ∀ n, 0 ≤ f n := fun n => by
    have hn : (0 : ℝ) ≤ n := n.cast_nonneg
    have hl : 0 ≤ Real.log (2 + ((n : ℝ) + 1)) := Real.log_nonneg (by linarith)
    simp only [hf]; positivity
  refine ⟨∑' n, f n + 1, add_pos_of_nonneg_of_pos (tsum_nonneg hf0) one_pos, fun y hy => ?_⟩
  have hy0 : 0 ≤ y := zero_le_one.trans hy
  have hle : ∀ n : ℕ, ((n : ℝ) + 1) ^ (-3 * b / 2) *
      (1 + y + Real.log (2 + ((n : ℝ) + 1))) ^ c ≤ (1 + y) ^ c * f n := fun n => by
    have hn : (0 : ℝ) ≤ n := n.cast_nonneg
    have hl : 0 ≤ Real.log (2 + ((n : ℝ) + 1)) := Real.log_nonneg (by linarith)
    have h : (1 + y + Real.log (2 + ((n : ℝ) + 1))) ^ c ≤
        (1 + y) ^ c * (1 + Real.log (2 + ((n : ℝ) + 1))) ^ c := by
      rw [← Real.mul_rpow (by positivity) (by positivity)]
      exact Real.rpow_le_rpow (by positivity) (by nlinarith) hc
    calc _ ≤ ((n : ℝ) + 1) ^ (-3 * b / 2) *
        ((1 + y) ^ c * (1 + Real.log (2 + ((n : ℝ) + 1))) ^ c) :=
          mul_le_mul_of_nonneg_left h (by positivity)
      _ = _ := by simp only [hf]; ring
  have h0 : ∀ n : ℕ, 0 ≤ ((n : ℝ) + 1) ^ (-3 * b / 2) *
      (1 + y + Real.log (2 + ((n : ℝ) + 1))) ^ c := fun n => by
    have hn : (0 : ℝ) ≤ n := n.cast_nonneg
    have hl : 0 ≤ Real.log (2 + ((n : ℝ) + 1)) := Real.log_nonneg (by linarith)
    positivity
  have hS := Summable.of_nonneg_of_le h0 hle (hs.mul_left _)
  refine ⟨hS, (hS.tsum_le_tsum hle (hs.mul_left _)).trans ?_⟩
  rw [tsum_mul_left, mul_comm]
  exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

/-- **U4.10-series.** -/
theorem U4_10_series_of : CriticalFK.S06.U4_10_series := by
  intro b hb c _
  obtain ⟨C, hC, h⟩ := series_real b hb (c : ℝ) c.cast_nonneg
  refine ⟨C, hC, fun y hy => ?_⟩
  simpa only [Real.rpow_natCast] using h y hy

end CriticalFK.P123
