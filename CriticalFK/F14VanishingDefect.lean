import CriticalFK.F14VanishingAverage
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace CriticalFK.F14
open Filter
open scoped Topology

lemma abs_le_quadratic {δ : ℝ} (hδ : 0 < δ) (x : ℝ) :
    |x| ≤ 1 / δ + δ * x ^ 2 := by
  have h := sq_nonneg (δ * |x| - 1)
  rw [sub_sq, mul_pow, sq_abs] at h
  apply (mul_le_mul_iff_right₀ hδ).mp
  field_simp
  nlinarith [mul_nonneg hδ.le (abs_nonneg x)]

lemma small_mass_test_bound (w x : ℕ → ℝ) (hw : ∀ q, 0 ≤ w q)
    (hs : Summable w) (h₂ : Summable (fun q => w q * (x q) ^ 2))
    {δ : ℝ} (hδ : 0 < δ) :
    Summable (fun q => w q * x q) ∧
      |∑' q, w q * x q| ≤ (∑' q, w q) / δ + δ * ∑' q, w q * (x q) ^ 2 := by
  have hm := (hs.div_const δ).add (h₂.mul_left δ)
  have hb (q : ℕ) : ‖w q * x q‖ ≤ w q / δ + δ * (w q * (x q) ^ 2) := by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw q)]
    calc
      _ ≤ w q * (1 / δ + δ * x q ^ 2) :=
        mul_le_mul_of_nonneg_left (abs_le_quadratic hδ (x q)) (hw q)
      _ = _ := by ring
  have ha := Summable.of_nonneg_of_le (fun q => norm_nonneg _) hb hm
  refine ⟨Summable.of_norm_bounded hm hb, ?_⟩
  calc
    _ ≤ ∑' q, ‖w q * x q‖ := norm_tsum_le_tsum_norm ha
    _ ≤ ∑' q, (w q / δ + δ * (w q * (x q) ^ 2)) := ha.tsum_le_tsum hb hm
    _ = _ := by rw [(hs.div_const δ).tsum_add (h₂.mul_left δ), tsum_div_const, tsum_mul_left]

lemma vanishing_mass_test (w x : ℕ → ℕ → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ᶠ p in atTop, (∀ q, 0 ≤ w p q) ∧ Summable (w p) ∧
      Summable (fun q => w p q * (x p q) ^ 2) ∧
      (∑' q, w p q * (x p q) ^ 2) ≤ B)
    (hm : Tendsto (fun p => ∑' q, w p q) atTop (𝓝 0)) :
    Tendsto (fun p => ∑' q, w p q * x p q) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let δ := ε / (2 * (B + 1))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hl := hm.div_const δ
  simp only [zero_div] at hl
  filter_upwards [hb, hl.eventually (gt_mem_nhds (half_pos hε))] with p hp hsmall
  rw [Real.dist_eq, sub_zero]
  apply (small_mass_test_bound (w p) (x p) hp.1 hp.2.1 hp.2.2.1 hδ).2.trans_lt
  have hδB : δ * B ≤ ε / 2 := by
    dsimp [δ]
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ (by positivity : 0 < 2 * (B + 1))).2
    nlinarith
  have hmul := mul_le_mul_of_nonneg_left hp.2.2.2 hδ.le
  linarith

end CriticalFK.F14
