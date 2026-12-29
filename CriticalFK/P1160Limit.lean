import CriticalFK.P1160Mass
import CriticalFK.P1311Law
import CriticalFK.P1376Free

/-! P1160: bounds between laws pass to almost sure limits as absolute continuity. -/
noncomputable section
open Set MeasureTheory Filter Topology TopologicalSpace
open scoped Classical ENNReal NNReal BoundedContinuousFunction
namespace CriticalFK.P1160

section general
variable {Ω Y E : Type} [MeasurableSpace Ω] [MeasurableSpace Y] [MeasurableSpace E] [TopologicalSpace E] [BorelSpace E]
  [PseudoMetrizableSpace E] {μ : Measure Ω} {ν : Measure Y} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
  {f : ℕ → Ω → E} {g : ℕ → Y → E} {u : Ω → E} {v : Y → E} {W : Set Ω} {Wj : ℕ → Set Ω} {K : ℝ≥0∞}

omit [IsFiniteMeasure μ] in
theorem limit_closed (hf : ∀ j, Measurable (f j)) (hg : ∀ j, Measurable (g j)) (hv : AEMeasurable v ν)
    (hWj : ∀ j, MeasurableSet (Wj j)) (hK : K ≠ ⊤)
    (h1 : ∀ᵐ ω ∂μ, Tendsto (fun j => f j ω) atTop (𝓝 (u ω))) (h2 : ∀ᵐ y ∂ν, Tendsto (fun j => g j y) atTop (𝓝 (v y)))
    (h3 : ∀ᵐ ω ∂μ, ω ∈ W → ∀ᶠ j in atTop, ω ∈ Wj j)
    (h4 : ∀ᶠ j in atTop, ∀ V, MeasurableSet V → μ (Wj j ∩ f j ⁻¹' V) ≤ K * ν (g j ⁻¹' V))
    {C : Set E} (hC : IsClosed C) : μ (W ∩ u ⁻¹' C) ≤ K * ν.map v C := by
  let _ := pseudoMetrizableSpacePseudoMetric E
  have fv : IsFiniteMeasure (ν.map v) := inferInstance
  have key : ∀ δ : ℝ, 0 < δ → μ (W ∩ u ⁻¹' C) ≤ K * ν.map v (Metric.thickening δ C) := by
    intro δ hδ
    let φ : E → ℝ≥0∞ := fun x => thickenedIndicator hδ C x
    have cφ : Continuous φ := ENNReal.continuous_coe.comp (thickenedIndicator hδ C).continuous
    have mφ : Measurable φ := cφ.measurable
    have φ1 : ∀ x, φ x ≤ 1 := fun x => ENNReal.coe_le_one_iff.2 (thickenedIndicator_le_one hδ C x)
    have a1 : μ (W ∩ u ⁻¹' C) ≤ ∫⁻ ω, liminf (fun j => (Wj j).indicator (fun ω => φ (f j ω)) ω) atTop ∂μ := by
      calc μ (W ∩ u ⁻¹' C) ≤ μ {ω | 1 ≤ liminf (fun j => (Wj j).indicator (fun ω => φ (f j ω)) ω) atTop} := by
            refine measure_mono_ae ?_
            filter_upwards [h1, h3] with ω hω hω' ⟨hw, hu⟩
            have t1 : Tendsto (fun j => (Wj j).indicator (fun ω => φ (f j ω)) ω) atTop (𝓝 (φ (u ω))) := by
              refine ((cφ.tendsto _).comp hω).congr' ?_
              filter_upwards [hω' hw] with j hj
              rw [indicator_of_mem hj]; rfl
            change 1 ≤ liminf _ _
            rw [t1.liminf_eq]
            have : thickenedIndicator hδ C (u ω) = 1 := thickenedIndicator_one hδ C hu
            simp only [φ, this]; exact le_rfl
        _ ≤ _ := by
            have m : Measurable fun ω => liminf (fun j => (Wj j).indicator (fun ω => φ (f j ω)) ω) atTop :=
              Measurable.liminf fun j => (mφ.comp (hf j)).indicator (hWj j)
            have := mul_meas_ge_le_lintegral (μ := μ) m 1
            rwa [one_mul] at this
    have a2 : ∀ᶠ j in atTop, ∫⁻ ω, (Wj j).indicator (fun ω => φ (f j ω)) ω ∂μ ≤ K * ∫⁻ y, φ (g j y) ∂ν := by
      filter_upwards [h4] with j hj
      have hle : (μ.restrict (Wj j)).map (f j) ≤ K • ν.map (g j) := by
        refine Measure.le_iff.2 fun V hV => ?_
        rw [Measure.map_apply (hf j) hV, Measure.restrict_apply (hf j hV), inter_comm, Measure.smul_apply, smul_eq_mul,
          Measure.map_apply (hg j) hV]
        exact hj V hV
      rw [lintegral_indicator (hWj j), ← lintegral_map mφ (hf j), ← lintegral_map mφ (hg j), ← smul_eq_mul,
        ← lintegral_smul_measure]
      exact lintegral_mono' hle le_rfl
    have a3 : Tendsto (fun j => ∫⁻ y, φ (g j y) ∂ν) atTop (𝓝 (∫⁻ y, φ (v y) ∂ν)) := by
      refine tendsto_lintegral_of_dominated_convergence (fun _ => 1) (fun j => mφ.comp (hg j)) (fun j => .of_forall fun y => φ1 _)
        (by simp) ?_
      filter_upwards [h2] with y hy using (cφ.tendsto _).comp hy
    have a4 : ∫⁻ y, φ (v y) ∂ν ≤ ν.map v (Metric.thickening δ C) := by
      rw [← lintegral_map' mφ.aemeasurable hv, ← lintegral_indicator_one Metric.isOpen_thickening.measurableSet]
      refine lintegral_mono fun x => ?_
      by_cases hx : x ∈ Metric.thickening δ C
      · rw [indicator_of_mem hx]; exact φ1 x
      · have : thickenedIndicator hδ C x = 0 := thickenedIndicator_zero hδ C hx
        simp only [φ, this]; exact zero_le
    calc μ (W ∩ u ⁻¹' C) ≤ _ := a1
      _ ≤ liminf (fun j => ∫⁻ ω, (Wj j).indicator (fun ω => φ (f j ω)) ω ∂μ) atTop :=
        lintegral_liminf_le fun j => (mφ.comp (hf j)).indicator (hWj j)
      _ ≤ liminf (fun j => K * ∫⁻ y, φ (g j y) ∂ν) atTop := liminf_le_liminf a2
      _ = K * ∫⁻ y, φ (v y) ∂ν := (ENNReal.Tendsto.const_mul a3 (.inr hK)).liminf_eq
      _ ≤ _ := mul_le_mul_right a4 _
  have t := tendsto_measure_thickening_of_isClosed (μ := ν.map v) (s := C) ⟨1, one_pos, measure_ne_top _ _⟩ hC
  refine ge_of_tendsto (ENNReal.Tendsto.const_mul t (.inr hK)) ?_
  filter_upwards [self_mem_nhdsWithin] with δ hδ using key δ hδ

/-- Null sets of the second limit are null for the first one, on the event `W`. -/
theorem limit_null (hf : ∀ j, Measurable (f j)) (hg : ∀ j, Measurable (g j)) (hu : AEMeasurable u μ) (hv : AEMeasurable v ν)
    (hWj : ∀ j, MeasurableSet (Wj j)) (hK : K ≠ ⊤)
    (h1 : ∀ᵐ ω ∂μ, Tendsto (fun j => f j ω) atTop (𝓝 (u ω))) (h2 : ∀ᵐ y ∂ν, Tendsto (fun j => g j y) atTop (𝓝 (v y)))
    (h3 : ∀ᵐ ω ∂μ, ω ∈ W → ∀ᶠ j in atTop, ω ∈ Wj j) (hW : MeasurableSet W)
    (h4 : ∀ᶠ j in atTop, ∀ V, MeasurableSet V → μ (Wj j ∩ f j ⁻¹' V) ≤ K * ν (g j ⁻¹' V))
    {A : Set E} (hA : NullMeasurableSet A (ν.map v)) (h5 : ∀ᵐ y ∂ν, v y ∈ A) : ∀ᵐ ω ∂μ, ω ∈ W → u ω ∈ A := by
  have h6 : ν.map v Aᶜ = 0 := by
    rw [Measure.map_apply₀ hv hA.compl]
    exact h5
  obtain ⟨N, hN, mN, h7⟩ := exists_measurable_superset_of_null h6
  have fu : IsFiniteMeasure ((μ.restrict W).map u) := inferInstance
  have h8 : (μ.restrict W).map u N = 0 := by
    let _ := pseudoMetrizableSpacePseudoMetric E
    rw [mN.measure_eq_iSup_isClosed_of_ne_top (measure_ne_top _ _)]
    simp only [ENNReal.iSup_eq_zero]
    intro C hC hc
    rw [Measure.map_apply_of_aemeasurable hu.restrict hc.measurableSet, Measure.restrict_apply' hW, inter_comm]
    refine le_antisymm ((limit_closed hf hg hv hWj hK h1 h2 h3 h4 hc).trans ?_) zero_le
    rw [measure_mono_null hC h7, mul_zero]
  rw [Measure.map_apply_of_aemeasurable hu.restrict mN] at h8
  have h9 : ∀ᵐ ω ∂μ.restrict W, u ω ∉ N := measure_eq_zero_iff_ae_notMem.1 h8
  filter_upwards [(ae_restrict_iff' hW).1 h9] with ω hω hw
  by_contra h
  exact hω hw (hN h)

end general
end CriticalFK.P1160
