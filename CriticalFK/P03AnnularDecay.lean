import CriticalFK.P03AnnularDefinitions
import SupercriticalLQGUniqueness.Uniqueness.Objects.BoundaryUnionRate.AroundAtMeas
import SupercriticalLQGUniqueness.B2.Strong.WeakOfStrong
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-! The library annular moment theorem includes Q=2. Its proof supplies the
scaling and annular probability estimates. Summable dyadic moments give decay
almost surely, without asserting independence of nested GFF annuli. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal
open SupercriticalLQGUniqueness
open SupercriticalLQGUniqueness.Uniqueness.Objects
namespace CriticalFK.P03

theorem tsum_radius_rpow_lt_top (α : ℝ) (hα : 0 < α) :
    (∑' n : ℕ, ENNReal.ofReal ((radius n : ℝ) ^ α)) < ∞ := by
  let ρ : ℝ≥0∞ := ENNReal.ofReal ((1 / 2 : ℝ) ^ α)
  have hρ : ρ < 1 := by
    dsimp [ρ]
    rw [← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff one_pos]
    exact Real.rpow_lt_one (by norm_num) (by norm_num) hα
  have heq (n : ℕ) : ENNReal.ofReal ((radius n : ℝ) ^ α) = ρ ^ (n + 1) := by
    dsimp [radius, ρ]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : 0 ≤ (1 / 2 : ℝ))]
    rw [mul_comm (↑(n + 1) : ℝ) α, Real.rpow_mul (by norm_num : 0 ≤ (1 / 2 : ℝ))]
    rw [Real.rpow_natCast, ENNReal.ofReal_pow (Real.rpow_nonneg (by norm_num) _)]
  simp_rw [heq]
  rw [ENNReal.tsum_geometric_add_one]
  exact ENNReal.mul_lt_top (hρ.trans ENNReal.one_lt_top)
    (ENNReal.inv_lt_top.mpr (tsub_pos_iff_lt.mpr hρ))

theorem ae_annularCost_tendsto
    {ξ : Set.Ioi (0 : ℝ)} {D : LQGMetric.DistC → LSCMetric}
    (hD : IsStrongLQGMetric ξ 2 D)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (h : Ω → LQGMetric.DistC) (hh : IsNormalizedWholePlaneGFF h P) (z : ℂ) :
    ∀ᵐ ω ∂P, Tendsto (annularCost (D (h ω)) z) atTop (𝓝 0) := by
  let p : ℝ := 1 / (ξ : ℝ)
  have hp : 0 < p := one_div_pos.mpr ξ.2
  have hpcrit : p < 2 * 2 / (ξ : ℝ) := by
    exact div_lt_div_of_pos_right (by norm_num) ξ.2
  obtain ⟨q, K, -, hK, hα, hmoment⟩ :=
    BoundaryUnionRate.normalizedAroundAt_positive_rate ξ 2 (by norm_num) D
      (B2.Strong.isWeakLQGMetric_of_isStrongLQGMetric hD) p hp hpcrit
  let α : ℝ := (ξ : ℝ) * 2 * p - q * p ^ 2 * ξ ^ 2 / 2
  let one : Set.Ioi (0 : ℝ) := ⟨1, by change (0 : ℝ) < 1; norm_num⟩
  let X : ℕ → Ω → ℝ≥0∞ := fun n ω =>
    BoundaryUnionRate.normalizedAroundAt ξ 2 D (h ω) (radius n) one z z
  have hm (n : ℕ) : Measurable (X n) :=
    (BoundaryUnionRate.measurable_normalizedAroundAt ξ 2 D hD.1 (radius n) one z z).comp
      hh.1.measurable
  have hpowm (n : ℕ) : AEMeasurable (fun ω => X n ω ^ p) P :=
    ((ENNReal.continuous_rpow_const.measurable).comp (hm n)).aemeasurable
  have hbound (n : ℕ) : (∫⁻ ω, X n ω ^ p ∂P) ≤ K * ENNReal.ofReal ((radius n : ℝ) ^ α) := by
    have hr : (radius n : ℝ) ≤ (one : ℝ) :=
      pow_le_one₀ (by norm_num) (by norm_num)
    simpa only [one, div_one] using hmoment P h hh (radius n) one hr z z
      (by simp [one])
  have hint : (∫⁻ ω, ∑' n, X n ω ^ p ∂P) < ∞ := by
    rw [lintegral_tsum hpowm]
    apply lt_of_le_of_lt (ENNReal.tsum_le_tsum hbound)
    rw [ENNReal.tsum_mul_left]
    exact ENNReal.mul_lt_top hK (tsum_radius_rpow_lt_top α hα)
  filter_upwards [ae_lt_top' (AEMeasurable.ennreal_tsum hpowm) hint.ne] with ω hsum
  have ht := ENNReal.tendsto_atTop_zero_of_tsum_ne_top hsum.ne
  have htX : Tendsto (fun n => X n ω) atTop (𝓝 0) := by
    have ht' := (ENNReal.continuous_rpow_const (y := 1 / p)).tendsto 0 |>.comp ht
    simpa only [Function.comp_def, ← ENNReal.rpow_mul, mul_one_div_cancel hp.ne', ENNReal.rpow_one,
      ENNReal.zero_rpow_of_pos (one_div_pos.2 hp)] using ht'
  let N : ℝ≥0∞ := AnnulusTails.nrm ξ 2 (h ω) 1 z
  have hN0 : N ≠ 0 := by
    dsimp [N, AnnulusTails.nrm]
    positivity
  have hNt : N ≠ ∞ := ENNReal.ofReal_ne_top
  have heq (n : ℕ) : annularCost (D (h ω)) z n = X n ω * N := by
    dsimp [X, BoundaryUnionRate.normalizedAroundAt, N, one, annularCost]
    rw [one_mul, show (1 / 2 : ℝ) * (radius n : ℝ) = (radius n : ℝ) / 2 by ring]
    exact (ENNReal.div_mul_cancel hN0 hNt).symm
  change Tendsto (fun n => annularCost (D (h ω)) z n) atTop (𝓝 0)
  simp_rw [heq]
  simpa only [zero_mul] using ENNReal.Tendsto.mul_const htX (Or.inr hNt)

end CriticalFK.P03
