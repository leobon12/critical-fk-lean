import CriticalFK.P31CriticalExponent
import CriticalFK.P31TailCharacteristic
import CriticalFK.P31SignedCompensation
import CriticalFK.P31SmallJumpMaximal

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace CriticalFK.P31

lemma critical_cos_tail_limit {c : ℝ} (hc : 0 ≤ c) (ξ : ℝ) :
    Tendsto (fun n => ∫ x in {x : ℝ | cutoff n < |x|},
      1 - Real.cos (ξ * x) ∂levyMeasure c 1 false) atTop (𝓝 (Real.pi * c * |ξ|)) := by
  have hA : ∀ n, MeasurableSet {x : ℝ | cutoff n < |x|} :=
    fun n => measurableSet_lt measurable_const measurable_abs
  have hf : Measurable (fun x : ℝ => 1 - Real.cos (ξ * x)) := by fun_prop
  have h := tendsto_integral_of_dominated_convergence
    (μ := levyMeasure c 1 false) (F := fun n => {x : ℝ | cutoff n < |x|}.indicator
      (fun x => 1 - Real.cos (ξ * x))) (f := fun x => 1 - Real.cos (ξ * x))
    (fun x => 1 - Real.cos (ξ * x))
    (fun n => (hf.indicator (hA n)).aestronglyMeasurable) (critical_cos_integrable hc ξ)
    (fun n => ae_of_all _ fun x => ?_) ?_
  · simpa only [integral_indicator (hA _), critical_cos_integral hc] using h
  · by_cases hx : x ∈ {x : ℝ | cutoff n < |x|}
    · rw [indicator_of_mem hx, Real.norm_eq_abs,
        abs_of_nonneg (sub_nonneg.mpr (Real.cos_le_one _))]
    · rw [indicator_of_notMem hx, norm_zero]
      exact sub_nonneg.mpr (Real.cos_le_one _)
  · filter_upwards [levy_ae_ne_zero c 1 false] with x hx
    have he : ∀ᶠ n in atTop, cutoff n < |x| :=
      cutoff_tendsto.eventually (gt_mem_nhds (abs_pos.mpr hx))
    apply tendsto_const_nhds.congr'
    filter_upwards [he] with n hn
    exact (indicator_of_mem (show x ∈ {x : ℝ | cutoff n < |x|} from hn) (fun x => 1 - Real.cos (ξ * x))).symm

theorem path_cauchy_characteristic {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : Ω → Measure JumpSpace} {Y : Ω → Path} {c : ℝ}
    (hc : 0 ≤ c) (hN : MoT.Lev.IsPoisson N (intensity c 1 false) P)
    (hm : Measurable N)
    (he : ∀ᵐ ω ∂P, eval (Y ω) = signedLimit c 1 false (N ω))
    (t : ℝ≥0) (ξ : ℝ) :
    (∫ ω, Complex.exp (Complex.I * (ξ : ℂ) * (eval (Y ω) t : ℂ)) ∂P) =
      Complex.exp (-(Real.pi * c * (t : ℝ) * |ξ| : ℝ) : ℂ) := by
  haveI := MoT.POIA.isProbabilityMeasure hN
  have hp : ∀ᵐ ω ∂P, Tendsto (fun n => cutoffSum (N ω) (cutoff n) t) atTop
      (𝓝 (eval (Y ω) t)) := by
    filter_upwards [signed_compensated (r := criticalIndex) hN hm hc, he] with ω hu he
    rw [he]
    have h := (hu t).tendsto_at (show t ∈ Iic t by simp)
    simpa only [criticalIndex, compensatedSum, cutoffDrift_critical, mul_zero, add_zero] using h
  have hl := tendsto_integral_of_dominated_convergence (μ := P)
    (F := fun n ω => Complex.exp (((ξ * cutoffSum (N ω) (cutoff n) t : ℝ) : ℂ) * Complex.I))
    (f := fun ω => Complex.exp (((ξ * eval (Y ω) t : ℝ) : ℂ) * Complex.I))
    (fun _ => (1 : ℝ)) (fun n => ?_) (integrable_const _) (fun n => ?_) ?_
  · have hr := Complex.continuous_exp.continuousAt.tendsto.comp
      (((Complex.continuous_ofReal.continuousAt.tendsto.comp (critical_cos_tail_limit hc ξ)).const_mul
        (-((t : ℝ) : ℂ))))
    have heq : ∀ n, (∫ ω, Complex.exp (((ξ * cutoffSum (N ω) (cutoff n) t : ℝ) : ℂ) * Complex.I) ∂P) =
        Complex.exp (-((t : ℝ) : ℂ) *
          ((∫ x in {x : ℝ | cutoff n < |x|}, 1 - Real.cos (ξ * x) ∂levyMeasure c 1 false : ℝ) : ℂ)) :=
      fun n => cutoff_characteristic hc criticalIndex (cutoff_pos n) hN hm t ξ
    have hlim := tendsto_nhds_unique hl (by simpa only [heq, Function.comp_def] using hr)
    calc
      _ = ∫ ω, Complex.exp (((ξ * eval (Y ω) t : ℝ) : ℂ) * Complex.I) ∂P := by
        apply integral_congr_ae
        exact ae_of_all _ fun ω => by congr 1; push_cast; ring
      _ = _ := hlim.trans (by congr 1; push_cast; ring)
  · apply (integrable_phase ?_).aestronglyMeasurable
    have h := (measurable_compensatedSum c 1 (cutoff n) false t).comp hm
    simp only [compensatedSum, cutoffDrift_critical, mul_zero, add_zero] at h
    exact measurable_const.mul h
  · exact ae_of_all _ fun ω => by simp only [Complex.norm_exp_ofReal_mul_I, le_refl]
  · filter_upwards [hp] with ω hω
    exact Complex.continuous_exp.continuousAt.tendsto.comp
      ((Complex.continuous_ofReal.continuousAt.tendsto.comp (hω.const_mul ξ)).mul_const _)

end CriticalFK.P31
