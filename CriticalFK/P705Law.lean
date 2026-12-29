import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable

/-! P705: two experiments whose finite laws differ by conditioning on an event which passes to the limit. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal BoundedContinuousFunction
namespace CriticalFK.P705

theorem bcf_bound {E : Type*} [TopologicalSpace E] (f : E →ᵇ ℝ≥0) : ∃ C : ℝ≥0, ∀ e, f e ≤ C := by
  obtain ⟨C, hC⟩ := f.isBounded_range.bddAbove
  exact ⟨C, fun e => hC (mem_range_self e)⟩

theorem conditioned_limit {A B S E : Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace S]
    [MeasurableSpace E] [TopologicalSpace E] [TopologicalSpace.PseudoMetrizableSpace E] [BorelSpace E]
    {P : Measure A} {Q : Measure B} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {u : ℕ → A → S} {v : ℕ → B → S} (hu : ∀ j, Measurable (u j)) (hv : ∀ j, Measurable (v j))
    {G : Set S} (hG : MeasurableSet G) {c : ℕ → ℝ≥0∞}
    (hl : ∀ j, P.map (u j) = c j • (Q.map (v j)).restrict G)
    {read : ℕ → S → E} (hr : ∀ j, Measurable (read j)) {X : A → E} {Y : B → E}
    (hX : ∀ᵐ a ∂P, Tendsto (fun j => read j (u j a)) atTop (𝓝 (X a)))
    (hY : ∀ᵐ b ∂Q, Tendsto (fun j => read j (v j b)) atTop (𝓝 (Y b)))
    {H : Set B} (hH : ∀ᵐ b ∂Q, ∀ᶠ j in atTop, (v j b ∈ G ↔ b ∈ H)) (hpos : Q H ≠ 0) :
    AEMeasurable X P ∧ AEMeasurable Y Q ∧ P.map X = (Q H)⁻¹ • (Q.restrict H).map Y := by
  have hmX : AEMeasurable X P :=
    aemeasurable_of_tendsto_metrizable_ae atTop (fun j => ((hr j).comp (hu j)).aemeasurable) hX
  have hmY : AEMeasurable Y Q :=
    aemeasurable_of_tendsto_metrizable_ae atTop (fun j => ((hr j).comp (hv j)).aemeasurable) hY
  have hind : ∀ᵐ b ∂Q, Tendsto (fun j => (v j ⁻¹' G).indicator (fun _ => (1 : ℝ≥0∞)) b) atTop
      (𝓝 (H.indicator (fun _ => 1) b)) := by
    filter_upwards [hH] with b hb
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hb] with j hj
    by_cases h : b ∈ H
    · simp [indicator, h, hj.2 h]
    · simp [indicator, h, mt hj.1 h]
  have hHm : NullMeasurableSet H Q := by
    have h1 : AEMeasurable (H.indicator (fun _ => (1 : ℝ≥0∞))) Q :=
      aemeasurable_of_tendsto_metrizable_ae atTop
        (fun j => (measurable_const.indicator (hv j hG)).aemeasurable) hind
    have h2 := h1.nullMeasurableSet_preimage (measurableSet_singleton (1 : ℝ≥0∞))
    convert h2 using 1
    ext b
    by_cases h : b ∈ H <;> simp [indicator, h]
  -- the integrals over the event
  have hlim (f : E →ᵇ ℝ≥0) : Tendsto (fun j => ∫⁻ b in v j ⁻¹' G, f (read j (v j b)) ∂Q) atTop
      (𝓝 (∫⁻ b in H, f (Y b) ∂Q)) := by
    have e1 (j : ℕ) : ∫⁻ b in v j ⁻¹' G, (f (read j (v j b)) : ℝ≥0∞) ∂Q =
        ∫⁻ b, (v j ⁻¹' G).indicator (fun _ => (1 : ℝ≥0∞)) b * f (read j (v j b)) ∂Q := by
      rw [← lintegral_indicator (hv j hG)]
      refine lintegral_congr fun b => ?_
      by_cases h : b ∈ v j ⁻¹' G <;> simp [indicator, h]
    have e2 : ∫⁻ b in H, (f (Y b) : ℝ≥0∞) ∂Q =
        ∫⁻ b, H.indicator (fun _ => (1 : ℝ≥0∞)) b * f (Y b) ∂Q := by
      rw [← lintegral_indicator₀ hHm]
      refine lintegral_congr fun b => ?_
      by_cases h : b ∈ H <;> simp [indicator, h]
    simp_rw [e1]
    rw [e2]
    obtain ⟨C, hC⟩ := bcf_bound f
    refine tendsto_lintegral_of_dominated_convergence' (fun _ => (C : ℝ≥0∞)) (fun j => ?_) (fun j => ?_) ?_ ?_
    · exact ((measurable_const.indicator (hv j hG)).mul
        (f.continuous.measurable.coe_nnreal_ennreal.comp ((hr j).comp (hv j)))).aemeasurable
    · refine ae_of_all _ fun b => ?_
      have h1 : (f (read j (v j b)) : ℝ≥0∞) ≤ C := by exact_mod_cast hC _
      by_cases h : b ∈ v j ⁻¹' G
      · simpa [indicator, h] using h1
      · simp [indicator, h]
    · simp
    · filter_upwards [hY, hind] with b h1 h2
      refine ENNReal.Tendsto.mul h2 (Or.inr ENNReal.coe_ne_top)
        (ENNReal.tendsto_coe.2 ((f.continuous.tendsto _).comp h1)) (Or.inr ?_)
      by_cases h : b ∈ H <;> simp [indicator, h]
  have hint (f : E → ℝ≥0∞) (hf : Measurable f) (j : ℕ) :
      ∫⁻ a, f (read j (u j a)) ∂P = c j * ∫⁻ b in v j ⁻¹' G, f (read j (v j b)) ∂Q := by
    have h1 := lintegral_map (μ := P) (hf.comp (hr j)) (hu j)
    have h2 := setLIntegral_map (μ := Q) hG (hf.comp (hr j)) (hv j)
    rw [hl j, lintegral_smul_measure, h2] at h1
    exact h1.symm
  have ha : Tendsto (fun j => Q (v j ⁻¹' G)) atTop (𝓝 (Q H)) := by
    have := hlim 1
    simpa using this
  have hc (j : ℕ) : c j * Q (v j ⁻¹' G) = 1 := by
    have := hint (fun _ => 1) measurable_const j
    simpa using this.symm
  have hc' (j : ℕ) : c j = (Q (v j ⁻¹' G))⁻¹ := ENNReal.eq_inv_of_mul_eq_one_left (hc j)
  have hcl : Tendsto c atTop (𝓝 (Q H)⁻¹) := by
    rw [show c = fun j => (Q (v j ⁻¹' G))⁻¹ from funext hc']
    exact ha.inv
  have : IsFiniteMeasure (P.map X) := inferInstance
  refine ⟨hmX, hmY, ext_of_forall_lintegral_eq_of_IsFiniteMeasure fun f => ?_⟩
  have hfm : Measurable fun e => (f e : ℝ≥0∞) := f.continuous.measurable.coe_nnreal_ennreal
  rw [lintegral_map' hfm.aemeasurable hmX, lintegral_smul_measure,
    lintegral_map' hfm.aemeasurable hmY.restrict]
  have h1 : Tendsto (fun j => ∫⁻ a, f (read j (u j a)) ∂P) atTop (𝓝 (∫⁻ a, f (X a) ∂P)) := by
    obtain ⟨C, hC⟩ := bcf_bound f
    refine tendsto_lintegral_of_dominated_convergence' (fun _ => (C : ℝ≥0∞))
      (fun j => (hfm.comp ((hr j).comp (hu j))).aemeasurable)
      (fun j => ae_of_all _ fun a => ENNReal.coe_le_coe.2 (hC _)) (by simp) ?_
    filter_upwards [hX] with a h
    exact ENNReal.tendsto_coe.2 ((f.continuous.tendsto _).comp h)
  have h2 : Tendsto (fun j => ∫⁻ a, f (read j (u j a)) ∂P) atTop
      (𝓝 ((Q H)⁻¹ * ∫⁻ b in H, f (Y b) ∂Q)) := by
    simp_rw [hint (fun e => (f e : ℝ≥0∞)) hfm]
    refine ENNReal.Tendsto.mul hcl (Or.inr ?_) (hlim f) (Or.inr (ENNReal.inv_ne_top.2 hpos))
    obtain ⟨C, hC⟩ := bcf_bound f
    have hb : ∫⁻ b in H, (f (Y b) : ℝ≥0∞) ∂Q ≤ ∫⁻ _ in H, (C : ℝ≥0∞) ∂Q :=
      lintegral_mono fun b => ENNReal.coe_le_coe.2 (hC _)
    refine ne_of_lt (hb.trans_lt ?_)
    simpa using ENNReal.mul_lt_top ENNReal.coe_lt_top (measure_lt_top Q H)
  exact tendsto_nhds_unique h1 h2

end CriticalFK.P705
