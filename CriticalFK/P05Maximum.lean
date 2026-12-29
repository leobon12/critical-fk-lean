import CriticalFK.P05MaximumTail

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Topology
open LQGMetric SupTail

namespace CriticalFK.P05

lemma maximum_rate_algebra {r C : ℝ} (hr : 0 < r)
    (hL : 1 ≤ Real.log r⁻¹) (hC : 0 ≤ C) :
    9 * r⁻¹ ^ 2 * Real.exp
      (-(2 * (Real.log r⁻¹ + C) + Real.log (Real.log r⁻¹)) ^ 2 /
        (2 * (Real.log r⁻¹ + C))) ≤ 9 * (Real.log r⁻¹)⁻¹ ^ 2 := by
  let L := Real.log r⁻¹
  have hLp : 0 < L := lt_of_lt_of_le zero_lt_one hL
  have hlog : 0 ≤ Real.log L := Real.log_nonneg hL
  have hden : 0 < 2 * (L + C) := by positivity
  have he : -(2 * (L + C) + Real.log L) ^ 2 / (2 * (L + C)) ≤
      -(2 * L) - 2 * Real.log L := by
    rw [div_le_iff₀ hden]
    nlinarith [sq_nonneg (Real.log L), mul_nonneg hC hLp.le, sq_nonneg C]
  have hexp : Real.exp L = r⁻¹ := Real.exp_log (inv_pos.2 hr)
  have hcancel : r⁻¹ ^ 2 * Real.exp (-(2 * L)) = 1 := by
    rw [show 2 * L = L + L by ring, Real.exp_neg, Real.exp_add, hexp]
    field_simp
  calc
    _ ≤ 9 * r⁻¹ ^ 2 * Real.exp (-(2 * L) - 2 * Real.log L) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 he) (by positivity)
    _ = 9 * L⁻¹ ^ 2 := by
      rw [sub_eq_add_neg, Real.exp_add,
        show 2 * Real.log L = Real.log L + Real.log L by ring,
        Real.exp_neg (Real.log L + Real.log L), Real.exp_add, Real.exp_log hLp]
      calc
        _ = 9 * (r⁻¹ ^ 2 * Real.exp (-(2 * L))) * (L * L)⁻¹ := by ring
        _ = _ := by rw [hcancel]; simp [sq]

theorem maximum_of_covariance_bounds
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (H : ℝ → ℂ → Ω → ℝ) (A C : ℝ) (hA : 0 < A) (hC : 0 ≤ C)
    (hG : ∀ r ∈ Ioo (0 : ℝ) 1, IsGaussianProcess (H r) P)
    (h0 : ∀ r ∈ Ioo (0 : ℝ) 1, ∀ z, ∫ ω, H r z ω ∂P = 0)
    (hc : ∀ r ∈ Ioo (0 : ℝ) 1, ∀ ω,
      ContinuousOn (fun z => H r z ω) (ferniqueBox 0 1))
    (hv : ∀ r ∈ Ioo (0 : ℝ) 1, ∀ z ∈ ferniqueBox 0 1,
      Var[H r z; P] ≤ Real.log r⁻¹ + C)
    (hi : ∀ r ∈ Ioo (0 : ℝ) 1, ∀ z ∈ ferniqueBox 0 1,
      ∀ w ∈ ferniqueBox 0 1, ‖z - w‖ ≤ r →
        ∫ ω, (H r w ω - H r z ω) ^ 2 ∂P ≤ A * ‖z - w‖ / r) :
    ∃ K : ℝ, 0 < K ∧
      Tendsto (fun r => P {ω | ∃ z ∈ ferniqueBox 0 1,
        2 * Real.log r⁻¹ + K * Real.log (Real.log r⁻¹) < H r z ω})
        (𝓝[>] 0) (𝓝 0) := by
  let B := ferniqueCF * Real.sqrt A
  have hB : 0 ≤ B := mul_nonneg ferniqueCF_pos.le (Real.sqrt_nonneg _)
  let K := 1 + 2 * C + B
  have hK : 0 < K := by dsimp [K]; linarith
  refine ⟨K, hK, ?_⟩
  have hL : Tendsto (fun r : ℝ => Real.log r⁻¹) (𝓝[>] 0) atTop :=
    Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero
  have hLL := Real.tendsto_log_atTop.comp hL
  have hrate : Tendsto (fun r : ℝ => ENNReal.ofReal (9 * (Real.log r⁻¹)⁻¹ ^ 2))
      (𝓝[>] 0) (𝓝 0) := by
    have h := ((tendsto_inv_atTop_zero.comp hL).pow 2).const_mul 9
    simpa using ENNReal.tendsto_ofReal h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds hrate (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [self_mem_nhdsWithin,
    (show ∀ᶠ r : ℝ in 𝓝[>] 0, r < 1 from
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ))) (eventually_lt_nhds zero_lt_one)),
    hL.eventually (eventually_ge_atTop 1),
    hLL.eventually (eventually_ge_atTop 1)] with r hr hr1 hL1 hLL1
  dsimp only [Function.comp_apply] at hLL1
  have hrr : r ∈ Ioo (0 : ℝ) 1 := ⟨hr, hr1⟩
  have hV : 0 < Real.log r⁻¹ + C := by linarith
  have hu : 0 ≤ 2 * (Real.log r⁻¹ + C) + Real.log (Real.log r⁻¹) := by linarith
  have hthreshold : B + (2 * (Real.log r⁻¹ + C) + Real.log (Real.log r⁻¹)) ≤
      2 * Real.log r⁻¹ + K * Real.log (Real.log r⁻¹) := by
    dsimp [K]
    nlinarith [mul_nonneg (show 0 ≤ 2 * C + B by linarith) (sub_nonneg.2 hLL1)]
  have htail := square_tail (hG r hrr) (h0 r hrr) hr hr1.le hA hV hu
    (hc r hrr) (hv r hrr) (hi r hrr)
  have hreal : P.real {ω | ∃ z ∈ ferniqueBox 0 1,
      2 * Real.log r⁻¹ + K * Real.log (Real.log r⁻¹) < H r z ω} ≤
      9 * (Real.log r⁻¹)⁻¹ ^ 2 := by
    refine (measureReal_mono ?_).trans (htail.trans (maximum_rate_algebra hr hL1 hC))
    rintro ω ⟨z, hz, hlt⟩
    exact ⟨z, hz, hthreshold.trans_lt hlt⟩
  rw [← ofReal_measureReal (measure_ne_top _ _)]
  exact ENNReal.ofReal_le_ofReal hreal

end CriticalFK.P05
