import CriticalFK.P31SmallJumpMaximal
import CriticalFK.P31PathConstruction

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace CriticalFK.P31

lemma varianceRate_tendsto (c : ℝ) (r : Index) (skew : Bool) :
    Tendsto (varianceRate c r skew) (𝓝[>] 0) (𝓝 0) := by
  have hr : 0 < 2 - (r : ℝ) := by linarith [r.property.2]
  have hp : Tendsto (fun δ : ℝ => δ ^ (2 - (r : ℝ))) (𝓝[>] 0) (𝓝 0) := by
    simpa only [id_eq, Real.zero_rpow hr.ne'] using
      (((continuousAt_id : ContinuousAt (fun x : ℝ => x) 0).rpow_const
        (Or.inr hr.le)).tendsto.mono_left nhdsWithin_le_nhds)
  change Tendsto (fun δ => c * (1 + positiveWeight skew r) * δ ^ (2 - (r : ℝ)) /
    (2 - (r : ℝ))) _ _
  simpa only [mul_zero, zero_div] using
    (hp.const_mul (c * (1 + positiveWeight skew r))).div_const (2 - (r : ℝ))

lemma maximal_bound_tendsto {c : ℝ} (hc : 0 < c) (r : Index) (skew : Bool)
    (T : ℝ≥0) {u : ℝ} (hu : 0 < u) :
    Tendsto (fun δ : ℝ => ENNReal.ofReal (2 * Real.exp
      (-u ^ 2 / (2 * (T * varianceRate c r skew δ + δ * u / 3)))))
        (𝓝[>] 0) (𝓝 0) := by
  have hd : Tendsto (fun δ : ℝ => 2 * (T * varianceRate c r skew δ + δ * u / 3))
      (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, ?_⟩
    · simpa using (((varianceRate_tendsto c r skew).const_mul (T : ℝ)).add
        ((tendsto_id.mono_left nhdsWithin_le_nhds).mul_const u |>.div_const 3)).const_mul 2
    · filter_upwards [self_mem_nhdsWithin] with δ hδ
      exact mul_pos (by norm_num) (add_pos_of_nonneg_of_pos
        (mul_nonneg T.coe_nonneg (varianceRate_pos hc r skew hδ).le)
        (div_pos (mul_pos hδ hu) (by norm_num)))
  have he : Tendsto (fun δ : ℝ => -u ^ 2 /
      (2 * (T * varianceRate c r skew δ + δ * u / 3))) (𝓝[>] 0) atBot := by
    simpa only [div_eq_mul_inv, Pi.inv_apply] using
      hd.inv_tendsto_nhdsGT_zero.const_mul_atTop_of_neg (neg_neg_of_pos (sq_pos_of_pos hu))
  have hz := (Real.tendsto_exp_atBot.comp he).const_mul 2
  simpa only [mul_zero, ENNReal.ofReal_zero, Function.comp_def] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp hz

theorem cutoff_convergence_in_probability {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → Measure JumpSpace} {Y : Ω → Path} {c : ℝ}
    (hc : 0 < c) (r : Index) (skew : Bool)
    (hmax : ExponentialMaximal P c r skew Y N) (T : ℝ≥0) {u : ℝ} (hu : 0 < u) :
    Tendsto (fun δ : ℝ => P {ω | ∃ t ≤ T,
      u < |eval (Y ω) t - compensatedSum c r skew (N ω) δ t|})
      (𝓝[>] 0) (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (maximal_bound_tendsto hc r skew T hu) (Eventually.of_forall fun _ => bot_le)
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  exact (hmax δ hδ T u hu).2

/-- One measurable path version carries both the pathwise compensated limit
and the quantitative estimate for every truncation level. -/
theorem quantitative_path_construction {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → Measure JumpSpace} {c : ℝ} {r : Index} {skew : Bool}
    (hN : MoT.Lev.IsPoisson N (intensity c r skew) P) (hm : Measurable N) (hc : 0 < c) :
    ∃ Y : Ω → Path, Measurable Y ∧
      (∀ᵐ ω ∂P, eval (Y ω) = signedLimit c r skew (N ω)) ∧
      MoT.Lev.IsLevy (fun t ω => eval (Y ω) t) P ∧
      (∀ᵐ ω ∂P, ∀ T : ℝ≥0,
        TendstoUniformlyOn (fun n => compensatedSum c r skew (N ω) (cutoff n))
          (eval (Y ω)) atTop (Iic T)) ∧
      ExponentialMaximal P c r skew Y N ∧
      (∀ T : ℝ≥0, ∀ u : ℝ, 0 < u →
        Tendsto (fun δ : ℝ => P {ω | ∃ t ≤ T,
          u < |eval (Y ω) t - compensatedSum c r skew (N ω) δ t|})
          (𝓝[>] 0) (𝓝 0)) := by
  obtain ⟨Y, hmY, he, hl, hu⟩ := path_construction hN hm hc.le
  have hmax := path_small_maximal hc r skew hN hm he
  exact ⟨Y, hmY, he, hl, hu, hmax, fun T u hu =>
    cutoff_convergence_in_probability hc r skew hmax T hu⟩

end CriticalFK.P31
