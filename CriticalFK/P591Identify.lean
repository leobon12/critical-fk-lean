import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Order.Filter.CountableSeparatingOn

/-! Identification of a stable limit: if finite readings converge almost surely to `h` on the
stable event, and converge in law to `f` on every event of `h`, then `f = h`. The masses of the
finite events converge to the mass of the stable one, so nothing is lost outside of it. -/
open Set MeasureTheory Filter Topology
open scoped ENNReal BoundedContinuousFunction
namespace CriticalFK.P591

/-- Two random elements with equal laws on every event of the second one are equal. -/
theorem ae_eq_of_events {α X : Type*} [MeasurableSpace α] [MeasurableSpace X]
    [StandardBorelSpace X] {ν : Measure α} {f h : α → X} (hf : AEMeasurable f ν)
    (hh : AEMeasurable h ν)
    (he : ∀ V : Set X, MeasurableSet V →
      (ν.restrict (h ⁻¹' V)).map f = (ν.restrict (h ⁻¹' V)).map h) : f =ᵐ[ν] h := by
  have hz : ∀ V : Set X, MeasurableSet V → ∀ᵐ z ∂ν, h z ∈ V → f z ∈ V := by
    intro V hV
    have hn : NullMeasurableSet (h ⁻¹' V) ν := hh.nullMeasurableSet_preimage hV
    refine (ae_restrict_iff'₀ hn).1 ?_
    have h0 : (ν.restrict (h ⁻¹' V)) (f ⁻¹' Vᶜ) = 0 := by
      rw [← Measure.map_apply_of_aemeasurable hf.restrict hV.compl, he V hV,
        Measure.map_apply_of_aemeasurable hh.restrict hV.compl]
      exact (ae_restrict_mem₀ hn : ∀ᵐ z ∂ν.restrict (h ⁻¹' V), h z ∈ V)
    exact h0
  refine EventuallyEq.of_forall_separating_mem_iff MeasurableSet fun V hV => ?_
  filter_upwards [hz V hV, hz Vᶜ hV.compl] with z h1 h2
  exact ⟨fun h => by_contra fun hn => h2 hn h, h1⟩

variable {α X : Type*} [MeasurableSpace α] [TopologicalSpace X] [MeasurableSpace X]
  [BorelSpace X] [TopologicalSpace.PseudoMetrizableSpace X] [StandardBorelSpace X]

theorem identify {μ : Measure α} {E : ℕ → Set α} {S : Set α}
    (hSE : ∀ z ∈ S, ∀ᶠ j in atTop, z ∈ E j) (hS : NullMeasurableSet S μ) (hSf : μ S ≠ ∞)
    (hEf : ∀ j, μ (E j) ≠ ∞) {g : ℕ → α → X} {f h : α → X} (hg : ∀ j, AEMeasurable (g j) μ)
    (hf : AEMeasurable f (μ.restrict S)) (hh : AEMeasurable h μ)
    (hlim : ∀ᵐ z ∂μ.restrict S, Tendsto (fun j => g j z) atTop (𝓝 (h z)))
    (hw : ∀ V : Set X, MeasurableSet V → ∀ φ : X →ᵇ ℝ,
      Tendsto (fun j => ∫ z in h ⁻¹' V, φ (g j z) ∂μ.restrict (E j)) atTop
        (𝓝 (∫ z in h ⁻¹' V, φ (f z) ∂μ.restrict S))) :
    f =ᵐ[μ.restrict S] h := by
  have : IsFiniteMeasure (μ.restrict S) := isFiniteMeasure_restrict.2 hSf
  set D : ℕ → Set α := fun j => toMeasurable μ (E j) with hD
  have hDm (j) : MeasurableSet (D j) := measurableSet_toMeasurable _ _
  have hDE (j) : μ.restrict (E j) = μ.restrict (D j) :=
    (Measure.restrict_toMeasurable (hEf j)).symm
  have hDf (j) : μ (D j) ≠ ∞ := by simpa [hD, measure_toMeasurable] using hEf j
  have hac : μ.restrict S ≪ μ := Measure.restrict_le_self.absolutelyContinuous
  have hbase (V : Set X) (hV : MeasurableSet V) : NullMeasurableSet (h ⁻¹' V) μ :=
    hh.nullMeasurableSet_preimage hV
  have hφ (φ : X →ᵇ ℝ) (j : ℕ) : AEStronglyMeasurable (fun z => φ (g j z)) μ :=
    (φ.continuous.measurable.comp_aemeasurable (hg j)).aestronglyMeasurable
  -- the part inside the stable event
  have hin (V : Set X) (hV : MeasurableSet V) (φ : X →ᵇ ℝ) :
      Tendsto (fun j => ∫ z in (h ⁻¹' V ∩ D j) ∩ S, φ (g j z) ∂μ) atTop
        (𝓝 (∫ z in h ⁻¹' V, φ (h z) ∂μ.restrict S)) := by
    have hT (j) : NullMeasurableSet (h ⁻¹' V ∩ D j) (μ.restrict S) :=
      ((hbase V hV).inter (hDm j).nullMeasurableSet).mono_ac hac
    have e1 (j) : ∫ z in (h ⁻¹' V ∩ D j) ∩ S, φ (g j z) ∂μ =
        ∫ z, (h ⁻¹' V ∩ D j).indicator (fun z => φ (g j z)) z ∂μ.restrict S := by
      rw [integral_indicator₀ (hT j), Measure.restrict_restrict₀ (hT j)]
    simp_rw [e1]
    rw [← integral_indicator₀ ((hbase V hV).mono_ac hac)]
    refine tendsto_integral_of_dominated_convergence (fun _ => ‖φ‖)
      (fun j => ((hφ φ j).mono_ac hac).indicator₀ (hT j)) (integrable_const _)
      (fun j => .of_forall fun z => ?_) ?_
    · exact (norm_indicator_le_norm_self _ _).trans (φ.norm_coe_le_norm _)
    · filter_upwards [hlim, ae_restrict_mem₀ hS] with z hz hzS
      have hev : ∀ᶠ j in atTop, (h ⁻¹' V ∩ D j).indicator (fun z => φ (g j z)) z =
          (h ⁻¹' V).indicator (fun z => φ (g j z)) z := by
        filter_upwards [hSE z hzS] with j hj
        have : z ∈ D j := subset_toMeasurable _ _ hj
        by_cases hzV : z ∈ h ⁻¹' V <;> simp [indicator, hzV, this]
      refine Tendsto.congr' (hev.mono fun _ h => h.symm) ?_
      by_cases hzV : z ∈ h ⁻¹' V
      · simp only [indicator_of_mem hzV]; exact (φ.continuous.tendsto _).comp hz
      · simp only [indicator_of_notMem hzV]; exact tendsto_const_nhds
  -- the mass outside vanishes
  have hout : Tendsto (fun j => μ.real (D j \ S)) atTop (𝓝 0) := by
    have h1 := hw univ .univ (BoundedContinuousFunction.const X 1)
    have h2 := hin univ .univ (BoundedContinuousFunction.const X 1)
    simp only [preimage_univ, Measure.restrict_univ, univ_inter,
      BoundedContinuousFunction.const_apply, integral_const, smul_eq_mul, mul_one,
      measureReal_restrict_apply_univ] at h1 h2
    have h3 := h1.sub h2
    rw [sub_self] at h3
    refine h3.congr fun j => ?_
    have : μ.real (E j) = μ.real (D j) := by simp [Measure.real, hD, measure_toMeasurable]
    rw [this, ← measureReal_inter_add_sdiff₀ (s := D j) hS (hDf j)]
    ring
  have hall (V : Set X) (hV : MeasurableSet V) (φ : X →ᵇ ℝ) :
      ∫ z in h ⁻¹' V, φ (f z) ∂μ.restrict S = ∫ z in h ⁻¹' V, φ (h z) ∂μ.restrict S := by
    refine tendsto_nhds_unique (hw V hV φ) ?_
    have hT (j) : NullMeasurableSet (h ⁻¹' V ∩ D j) μ :=
      (hbase V hV).inter (hDm j).nullMeasurableSet
    have hi (j) : IntegrableOn (fun z => φ (g j z)) (h ⁻¹' V ∩ D j) μ := by
      have : IsFiniteMeasure (μ.restrict (h ⁻¹' V ∩ D j)) :=
        isFiniteMeasure_restrict.2 (measure_ne_top_of_subset inter_subset_right (hDf j))
      exact Integrable.of_bound ((hφ φ j).mono_ac Measure.restrict_le_self.absolutelyContinuous)
        ‖φ‖ (.of_forall fun z => φ.norm_coe_le_norm _)
    have e (j) : ∫ z in h ⁻¹' V, φ (g j z) ∂μ.restrict (E j) =
        ∫ z in (h ⁻¹' V ∩ D j) ∩ S, φ (g j z) ∂μ +
          ∫ z in (h ⁻¹' V ∩ D j) \ S, φ (g j z) ∂μ := by
      rw [hDE, Measure.restrict_restrict₀ ((hbase V hV).mono_ac
        Measure.restrict_le_self.absolutelyContinuous), integral_inter_add_sdiff₀ hS (hi j)]
    simp_rw [e]
    have h0 : Tendsto (fun j => ∫ z in (h ⁻¹' V ∩ D j) \ S, φ (g j z) ∂μ) atTop (𝓝 0) := by
      refine squeeze_zero_norm (a := fun j => ‖φ‖ * μ.real (D j \ S)) (fun j => ?_)
        (by simpa using hout.const_mul ‖φ‖)
      have hsub : (h ⁻¹' V ∩ D j) \ S ⊆ D j \ S := sdiff_subset_sdiff_left inter_subset_right
      have hfin : μ (D j \ S) ≠ ∞ := measure_ne_top_of_subset sdiff_subset (hDf j)
      refine (norm_setIntegral_le_of_norm_le_const
        (lt_of_le_of_lt (measure_mono hsub) hfin.lt_top)
        (fun z _ => φ.norm_coe_le_norm _)).trans ?_
      exact mul_le_mul_of_nonneg_left (measureReal_mono hsub hfin) (norm_nonneg _)
    simpa using (hin V hV φ).add h0
  refine ae_eq_of_events hf (hh.mono_ac hac) fun V hV => ?_
  have := Measure.isFiniteMeasure_map ((μ.restrict S).restrict (h ⁻¹' V)) f
  have := Measure.isFiniteMeasure_map ((μ.restrict S).restrict (h ⁻¹' V)) h
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun φ => ?_
  rw [integral_map hf.restrict φ.continuous.measurable.aestronglyMeasurable,
    integral_map (hh.mono_ac hac).restrict φ.continuous.measurable.aestronglyMeasurable]
  exact hall V hV φ

end CriticalFK.P591
#print axioms CriticalFK.P591.identify
