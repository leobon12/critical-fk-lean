import CriticalFK.P383HeatTail
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal
namespace CriticalFK.P383
open PositiveQMetric AlmostSureLFPP.Exq
open HigherDimLQGMetric (normLGFLaw)
open LQGMetric (heatMollify)

theorem gaussian_exponents {a k V c b : ℝ} (hgap : 2 * k < a ^ 2)
    (hV : 0 ≤ V) (hc : 0 < c) (hb : 0 < b) :
    ∀ᶠ L : ℝ in atTop,
      -(a * L) ^ 2 / (2 * (L + V)) ≤ -k * L ∧
      -c * (b * L) ^ 2 ≤ -k * L := by
  have hd : 0 < a ^ 2 - 2 * k := sub_pos.mpr hgap
  have hcb : 0 < c * b ^ 2 := mul_pos hc (sq_pos_of_pos hb)
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    eventually_ge_atTop (2 * k * V / (a ^ 2 - 2 * k)),
    eventually_ge_atTop (k / (c * b ^ 2))] with L hL h1 h2
  have hL0 : 0 ≤ L := by linarith
  have hden : 0 < 2 * (L + V) := by positivity
  have hp1 := mul_le_mul_of_nonneg_right ((div_le_iff₀ hd).mp h1) hL0
  have hp2 := mul_le_mul_of_nonneg_right ((div_le_iff₀ hcb).mp h2) hL0
  constructor
  · rw [neg_div, neg_mul, neg_le_neg_iff]
    apply (le_div_iff₀ hden).mpr
    nlinarith only [hp1]
  · nlinarith only [hp2]

/-- Any threshold strictly above sqrt(2) yields a box probability of order
epsilon to a power strictly greater than one. -/
theorem heat_ball_power {t : ℝ} (ht : Real.sqrt 2 < t) :
    ∃ k D : ℝ, 1 < k ∧ 0 < D ∧
      ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ z : ℂ, ‖z‖ ≤ 4 →
        normLGFLaw 2 {g | ∃ w : ℂ, ‖w - z‖ ≤ 2 * ε ∧
          t * Real.log ε⁻¹ < |heatMollify ε (toC g) w|} ≤
            ENNReal.ofReal (D * ε ^ k) := by
  obtain ⟨a, ha, hat⟩ := exists_between ht
  have ha0 : 0 < a := lt_of_le_of_lt (Real.sqrt_nonneg _) ha
  have ha2 : 1 < a ^ 2 / 2 := by
    have hs := (sq_lt_sq₀ (Real.sqrt_nonneg 2) ha0.le).mpr ha
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  obtain ⟨k, hk, hka⟩ := exists_between ha2
  obtain ⟨c, C, hc, hC, htail⟩ := heat_ball_tail
  let V := ConformalDimension.Chaos.sphVarConst 2 4 + 1
  have hV : 0 ≤ V := by
    have := ConformalDimension.Chaos.sphVarConst_nonneg
      (d := 2) (by norm_num : (0 : ℝ) ≤ 4)
    dsimp [V]
    linarith
  have hexp := gaussian_exponents (by linarith : 2 * k < a ^ 2) hV hc
    (sub_pos.mpr hat)
  have hlog : Tendsto (fun ε : ℝ => -Real.log ε) (𝓝[>] 0) atTop :=
    tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
  have hε1 : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε ≤ 1 :=
    (eventually_le_nhds (by norm_num : (0 : ℝ) < 1)).filter_mono nhdsWithin_le_nhds
  refine ⟨k, 2 + C, hk, by positivity, ?_⟩
  filter_upwards [self_mem_nhdsWithin, hε1, hlog.eventually hexp] with ε hε hε1 hE z hz
  have hε : 0 < ε := hε
  have hL : 0 ≤ -Real.log ε := neg_nonneg.mpr (Real.log_nonpos hε.le hε1)
  have ht0 := htail ε hε hε1 z hz (a * (-Real.log ε))
    ((t - a) * (-Real.log ε)) (mul_nonneg ha0.le hL)
    (mul_nonneg (sub_pos.mpr hat).le hL)
  have he : a * (-Real.log ε) + (t - a) * (-Real.log ε) =
      t * Real.log ε⁻¹ := by rw [Real.log_inv]; ring
  rw [he] at ht0
  have he1 : -(a * -Real.log ε) ^ 2 /
      (2 * (-Real.log ε + ConformalDimension.Chaos.sphVarConst 2 4 + 1)) ≤
      Real.log ε * k := by simpa [V, add_assoc, mul_comm] using hE.1
  have he2 : -c * ((t - a) * -Real.log ε) ^ 2 ≤ Real.log ε * k := by
    nlinarith only [hE.2]
  refine ht0.trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [Real.rpow_def_of_pos hε]
  have h1 := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he1) (by norm_num : (0 : ℝ) ≤ 2)
  have h2 := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he2) hC.le
  nlinarith only [h1, h2]

end CriticalFK.P383
