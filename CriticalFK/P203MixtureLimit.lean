import CriticalFK.P203FieldLimit
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Identifying a fixed field marginal from fresh conditional laws in
expanding random domains. No measurability of a supremum over test events
is assumed: dominated convergence is applied separately to each event. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal

namespace CriticalFK.P203
open Lib.N25_2

theorem tendsto_measure_real_of_tv {X : Type} [MeasurableSpace X]
    (ν : ℕ → Measure X) (ρ : Measure X)
    [∀ n, IsFiniteMeasure (ν n)] [IsFiniteMeasure ρ]
    (h : Tendsto (fun n => tv (ν n) ρ) atTop (𝓝 0))
    {A : Set X} (hA : MeasurableSet A) :
    Tendsto (fun n => (ν n A).toReal) atTop (𝓝 ((ρ A).toReal)) := by
  rw [Metric.tendsto_nhds] at h ⊢
  intro ε hε
  filter_upwards [h ε hε] with n hn
  rw [Real.dist_eq] at hn ⊢
  have htv : tv (ν n) ρ < ε := by
    simpa only [sub_zero, abs_of_nonneg tv_nonneg] using hn
  exact (le_tv hA).trans_lt htv

theorem mixture_setwise_limit {Ω X : Type} [MeasurableSpace Ω] [MeasurableSpace X]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (κ : ℕ → Kernel Ω X) [∀ n, IsMarkovKernel (κ n)]
    (ρ : Measure X) [IsProbabilityMeasure ρ]
    (hlim : ∀ᵐ ω ∂μ, Tendsto (fun n => tv (κ n ω) ρ) atTop (𝓝 0))
    {A : Set X} (hA : MeasurableSet A) :
    Tendsto (fun n => ((μ.bind (κ n)) A).toReal) atTop (𝓝 ((ρ A).toReal)) := by
  have he (n : ℕ) : ((μ.bind (κ n)) A).toReal = ∫ ω, (κ n ω A).toReal ∂μ := by
    rw [Measure.bind_apply hA (κ n).measurable.aemeasurable]
    exact (integral_toReal ((κ n).measurable_coe hA).aemeasurable
      (ae_of_all _ fun ω => measure_lt_top (κ n ω) A)).symm
  simp_rw [he]
  have h := tendsto_integral_of_dominated_convergence (μ := μ)
    (F := fun n ω => (κ n ω A).toReal) (f := fun _ => (ρ A).toReal)
    (fun _ => (1 : ℝ))
    (fun n => ((κ n).measurable_coe hA).ennreal_toReal.aestronglyMeasurable)
    (integrable_const _) (fun n => ae_of_all _ fun ω => ?_) ?_
  · simpa using h
  · rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using
      (prob_le_one : κ n ω A ≤ 1))
  · filter_upwards [hlim] with ω hω
    exact tendsto_measure_real_of_tv (fun n => κ n ω) ρ hω hA

/-- If every fresh-domain representation has the same marginal, the local
whole-plane limit identifies that marginal exactly. -/
theorem fixed_mixture_eq_of_tv_limit {Ω X : Type} [MeasurableSpace Ω] [MeasurableSpace X]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (κ : ℕ → Kernel Ω X) [∀ n, IsMarkovKernel (κ n)]
    (ρ ν : Measure X) [IsProbabilityMeasure ρ] [IsProbabilityMeasure ν]
    (hν : ∀ n, μ.bind (κ n) = ν)
    (hlim : ∀ᵐ ω ∂μ, Tendsto (fun n => tv (κ n ω) ρ) atTop (𝓝 0)) : ν = ρ := by
  ext A hA
  have h := mixture_setwise_limit μ κ ρ hlim hA
  simp_rw [hν] at h
  have he : (ν A).toReal = (ρ A).toReal := tendsto_nhds_unique tendsto_const_nhds h
  simpa only [ENNReal.ofReal_toReal (measure_ne_top _ _)] using congrArg ENNReal.ofReal he

end CriticalFK.P203
