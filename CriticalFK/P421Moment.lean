import CriticalFK.P34MomentFinal
import Mathlib.Analysis.SpecificLimits.Normed

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal BigOperators Classical
namespace CriticalFK.P421

lemma dyadic_moment_summable {θ : ℝ} (hθ : θ < 1) :
    Summable (fun k : ℕ => ((2:ℝ)^(k+1))^θ * ((k:ℝ)+1) / (2:ℝ)^k) := by
  let r : ℝ := (2:ℝ)^(θ-1)
  have hr0 : 0 < r := by positivity
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hr : ‖r‖ < 1 := by rwa [Real.norm_of_nonneg hr0.le]
  have hs := ((summable_pow_mul_geometric_of_norm_lt_one 1 hr).add
    (summable_geometric_of_norm_lt_one hr)).mul_left ((2:ℝ)^θ)
  apply hs.congr
  intro k
  have e : r^k = ((2:ℝ)^k)^θ / (2:ℝ)^k := by
    rw [show r = (2:ℝ)^(θ-1) from rfl, Real.rpow_sub (by norm_num), Real.rpow_one,
      div_pow, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
      mul_comm θ, Real.rpow_mul (by norm_num), Real.rpow_natCast]
  rw [e, pow_one, pow_succ, Real.mul_rpow (by positivity) (by norm_num)]
  ring

/-- Dyadic tails with the logarithmic loss still give every moment below one. -/
theorem moment_of_logarithmic_tail {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Ω : Type*) [MeasurableSpace Ω]
      (μ : Measure Ω) [IsProbabilityMeasure μ] (M : Ω → ℝ),
      Measurable M → (∀ ω, 0 ≤ M ω) → ∀ K : ℝ, 0 ≤ K →
      (∀ k : ℕ, μ {ω | (2:ℝ)^k < M ω} ≤
        ENNReal.ofReal (K * ((k:ℝ)+1) / (2:ℝ)^k)) →
      (∫⁻ ω, ENNReal.ofReal (1 + M ω ^ θ) ∂μ) ≤
        ENNReal.ofReal (C * (1+K)) := by
  let g : ℕ → ℝ := fun k => ((2:ℝ)^(k+1))^θ * ((k:ℝ)+1) / (2:ℝ)^k
  have hg : Summable g := dyadic_moment_summable hθ1
  have hg0 : ∀ k, 0 ≤ g k := fun k => by dsimp [g]; positivity
  let G := ∑' k, g k
  have hG : 0 ≤ G := tsum_nonneg hg0
  refine ⟨2+G, by linarith, fun Ω _ μ _ M hM h0 K hK ht => ?_⟩
  have hset (k : ℕ) : MeasurableSet {ω | (2:ℝ)^k < M ω} :=
    measurableSet_lt measurable_const hM
  calc
    _ ≤ ∫⁻ ω, (2 + ∑' k : ℕ, {ω | (2:ℝ)^k < M ω}.indicator
        (fun _ => ENNReal.ofReal (((2:ℝ)^(k+1))^θ)) ω) ∂μ := by
      refine lintegral_mono fun ω => (P34.layer (h0 ω) hθ).trans (le_of_eq ?_)
      simp only [indicator_apply, mem_ofPred_eq]
    _ = 2 + ∑' k : ℕ, ENNReal.ofReal (((2:ℝ)^(k+1))^θ) *
        μ {ω | (2:ℝ)^k < M ω} := by
      rw [lintegral_add_left measurable_const, lintegral_const,
        lintegral_tsum fun k => (measurable_const.indicator (hset k)).aemeasurable]
      simp only [measure_univ, mul_one]
      congr 1
      exact tsum_congr fun k => lintegral_indicator_const (hset k) _
    _ ≤ 2 + ∑' k : ℕ, ENNReal.ofReal (K * g k) := by
      gcongr with k
      have he : K * g k = ((2:ℝ)^(k+1))^θ * (K * ((k:ℝ)+1) / (2:ℝ)^k) := by
        dsimp [g]; ring
      rw [he, ENNReal.ofReal_mul (by positivity)]
      gcongr
      exact ht k
    _ = ENNReal.ofReal (2+K*G) := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => mul_nonneg hK (hg0 k))
        (hg.mul_left K), tsum_mul_left]
      rw [ENNReal.ofReal_add (by norm_num) (by positivity)]
      simp [G]
    _ ≤ _ := ENNReal.ofReal_le_ofReal (by nlinarith)

end CriticalFK.P421
