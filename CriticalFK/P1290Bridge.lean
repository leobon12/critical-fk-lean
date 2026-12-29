import CriticalFK.P559PlanDefs
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.MeasureTheory.Integral.Indicator

/-! The weak-measure bridge on a general pseudometrizable Borel space.
Closed inner approximation is enough: no compactness, no Polish property. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal BoundedContinuousFunction
namespace CriticalFK.P1290
open P559

section General
variable {X : Type} [TopologicalSpace X] [MeasurableSpace X]

/-- Total masses converge under weak convergence of finite measures. -/
theorem mass_tendsto {μ : ℕ → Measure X} {ν : Measure X} (h : S03.WeakLimit μ ν) :
    Tendsto (fun j => μ j univ) atTop (𝓝 (ν univ)) := by
  obtain ⟨h1, h2, h3⟩ := h
  have := h3 (BoundedContinuousFunction.const X 1)
  simp only [BoundedContinuousFunction.const_apply, integral_const, smul_eq_mul, mul_one] at this
  exact (ENNReal.tendsto_toReal_iff (fun j => measure_ne_top _ _) (measure_ne_top _ _)).1 this

omit [TopologicalSpace X] in
theorem mass_mul_normalized (x₀ : X) (μ : Measure X) [IsFiniteMeasure μ] (s : Set X) :
    μ s = μ univ * normalized x₀ μ s := by
  unfold normalized
  split_ifs with h
  · rw [h, zero_mul]
    exact measure_mono_null (subset_univ s) h
  · rw [Measure.smul_apply, smul_eq_mul, ← mul_assoc,
      ENNReal.mul_inv_cancel h (measure_ne_top _ _), one_mul]

variable [TopologicalSpace.PseudoMetrizableSpace X] [BorelSpace X]

theorem coupling_open_estimate (x₀ : X) (μ : ℕ → Measure X) (ν : Measure X)
    (S : X → Prop) (B : X → Bool) (hw : S03.WeakLimit μ ν)
    (hc : TestCouplings x₀ μ ν S B) (ε : ℝ≥0∞) (hε : 0 < ε) :
    ∃ G : Set X, IsOpen G ∧ MeasurableSet G ∧ ν {x | S x ∧ x ∉ G} ≤ ε ∧
      ∀ᶠ j in atTop, μ j {x | x ∈ G ∧ B x = false} ≤ ε := by
  obtain ⟨hS, hB, hcoup⟩ := hc
  have hfin := hw.1
  have hνf := hw.2.1
  by_cases hν : ν = 0
  · exact ⟨∅, isOpen_empty, MeasurableSet.empty, by simp [hν], by simp⟩
  let : PseudoMetricSpace X := TopologicalSpace.pseudoMetrizableSpacePseudoMetric X
  obtain ⟨K, hKS, hKc, hK⟩ := hS.exists_isClosed_sdiff_lt (measure_ne_top ν _) hε.ne'
  let G : ℕ → Set X := fun m => Metric.thickening (1 / ((m : ℝ) + 1)) K
  have hGo : ∀ m, IsOpen (G m) := fun m => Metric.isOpen_thickening
  by_contra hcon
  have hfreq : ∀ m, ∃ᶠ j in atTop, ε < μ j {x | x ∈ G m ∧ B x = false} := by
    intro m
    by_contra hm
    refine hcon ⟨G m, hGo m, (hGo m).measurableSet, ?_, ?_⟩
    · refine (measure_mono ?_).trans hK.le
      rintro x ⟨hx, hxG⟩
      exact ⟨hx, fun hxK => hxG (Metric.self_subset_thickening (by positivity) K hxK)⟩
    · simpa only [Filter.Frequently, not_not, not_lt] using hm
  obtain ⟨ι, hι, hbad⟩ := extraction_forall_of_frequently hfreq
  obtain ⟨κ, hκ, Ξ, _, Q, Y, Z, hQ, hY, hZ, hYl, hZl, hae⟩ := hcoup hν ι hι
  let A : ℕ → Set Ξ := fun j => Y j ⁻¹' {x | x ∈ G (κ j) ∧ B x = false}
  have hEm : ∀ m, MeasurableSet {x | x ∈ G m ∧ B x = false} := fun m =>
    (hGo m).measurableSet.inter (hB (measurableSet_singleton false))
  have hA0 : Tendsto (fun j => Q (A j)) atTop (𝓝 (Q ∅)) := by
    refine tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure atTop
      MeasurableSet.empty (fun j => hY j (hEm _)) ?_
    filter_upwards [hae] with ω hω
    simp only [mem_empty_iff_false, iff_false]
    by_contra hcf
    have hfr : ∃ᶠ j in atTop, ω ∈ A j := by
      simpa only [Filter.Frequently] using hcf
    have hle : Metric.infEDist (Z ω) K ≤ 0 := by
      have hr : Tendsto (fun j : ℕ => ENNReal.ofReal (1 / ((κ j : ℝ) + 1))) atTop (𝓝 0) := by
        have := (ENNReal.tendsto_ofReal
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))).comp hκ.tendsto_atTop
        rw [ENNReal.ofReal_zero] at this
        exact this
      exact le_of_tendsto_of_tendsto_of_frequently
        ((Metric.continuous_infEDist.tendsto _).comp hω.1) hr
        (hfr.mono fun j hj => (Metric.mem_thickening_iff_infEDist_lt.1 hj.1).le)
    have hZK : Z ω ∈ K := by
      rw [← hKc.closure_eq, Metric.mem_closure_iff_infEDist_zero]
      exact le_antisymm hle zero_le
    obtain ⟨j, hj, hj'⟩ := (hfr.and_eventually (hω.2 (hKS hZK))).exists
    exact absurd (hj.2.symm.trans hj') (by simp)
  have hprod := ENNReal.Tendsto.mul ((mass_tendsto hw).comp (hι.comp hκ).tendsto_atTop)
    (Or.inr (by simp)) hA0 (Or.inr (measure_ne_top ν univ))
  rw [measure_empty, mul_zero] at hprod
  obtain ⟨j, hj⟩ := (hprod.eventually_lt_const hε).exists
  refine absurd hj (not_lt.2 ?_)
  have h1 := (hbad (κ j)).le
  rw [mass_mul_normalized x₀, ← hYl j, Measure.map_apply (hY j) (hEm _)] at h1
  exact h1

theorem closed_support (μ : ℕ → Measure X) (ν : Measure X) (C : Set X)
    (hw : S03.WeakLimit μ ν) (hC : IsClosed C) (h0 : ∀ j, μ j Cᶜ = 0) : ν Cᶜ = 0 := by
  have hνf := hw.2.1
  let : PseudoMetricSpace X := TopologicalSpace.pseudoMetrizableSpacePseudoMetric X
  rcases C.eq_empty_or_nonempty with rfl | hne
  · rw [compl_empty] at h0 ⊢
    refine tendsto_nhds_unique (mass_tendsto hw) ?_
    simp only [h0, tendsto_const_nhds]
  let f : X →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x => min 1 (Metric.infDist x C))
    (continuous_const.min (Metric.continuous_infDist_pt C)) 1 (fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (le_min zero_le_one Metric.infDist_nonneg)]
      exact min_le_left _ _)
  have hf : ∀ x, f x = min 1 (Metric.infDist x C) := fun _ => rfl
  have hμ : ∀ j, ∫ x, f x ∂μ j = 0 := by
    intro j
    refine integral_eq_zero_of_ae ?_
    filter_upwards [show ∀ᵐ x ∂μ j, x ∈ C from h0 j] with x hx
    simp [hf, Metric.infDist_zero_of_mem hx]
  have hν : ∫ x, f x ∂ν = 0 := by
    refine tendsto_nhds_unique (hw.2.2 f) ?_
    simp only [hμ, tendsto_const_nhds]
  have hnn : 0 ≤ᵐ[ν] fun x => f x :=
    Eventually.of_forall fun x => le_min zero_le_one Metric.infDist_nonneg
  have hz := (integral_eq_zero_iff_of_nonneg_ae hnn (f.integrable ν)).1 hν
  change ∀ᵐ x ∂ν, x ∈ C
  filter_upwards [hz] with x hx
  rw [hC.mem_iff_infDist_zero hne]
  have hx' : min 1 (Metric.infDist x C) = 0 := hx
  rcases min_choice 1 (Metric.infDist x C) with h | h
  · rw [h] at hx'; exact absurd hx' one_ne_zero
  · rw [← h, hx']

end General
end CriticalFK.P1290
