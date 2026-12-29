import CriticalFK.P563Plan
import CriticalFK.P562Records
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Measure.Portmanteau

noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal BoundedContinuousFunction
namespace CriticalFK.P1301

/-- Weak convergence of probability laws may be tested on bounded Lipschitz functions. -/
theorem weakLimit_of_lipschitz {G : Type*} [PseudoEMetricSpace G] [MeasurableSpace G]
    [BorelSpace G] (μ : ℕ → Measure G) (ν : Measure G)
    [hμ : ∀ n, IsProbabilityMeasure (μ n)] [hν : IsProbabilityMeasure ν]
    (h : ∀ f : G → ℝ, (∃ C : ℝ, ∀ x y, dist (f x) (f y) ≤ C) → (∃ L, LipschitzWith L f) →
      Tendsto (fun n => ∫ x, f x ∂μ n) atTop (𝓝 (∫ x, f x ∂ν))) :
    S03.WeakLimit μ ν := by
  refine ⟨fun n => inferInstance, inferInstance, ?_⟩
  let μ' : ℕ → ProbabilityMeasure G := fun n => ⟨μ n, hμ n⟩
  let ν' : ProbabilityMeasure G := ⟨ν, hν⟩
  have h' : Tendsto μ' atTop (𝓝 ν') :=
    tendsto_iff_forall_lipschitz_integral_tendsto.2 h
  exact ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 h'

/-- **Lifting a graph limit.** If the laws of e converge, and the laws of (π e, w_j e)
converge to the graph of a bounded measurable function u of π e, then the laws of
(e, w_j e) converge to the graph of u ∘ π. -/
theorem graph_lift {E X : Type*} [TopologicalSpace E] [TopologicalSpace.PseudoMetrizableSpace E]
    [MeasurableSpace E] [BorelSpace E] [TopologicalSpace X]
    [TopologicalSpace.PseudoMetrizableSpace X] [MeasurableSpace X] [BorelSpace X]
    (R : ℕ → Measure E) (R₀ : Measure E) [∀ j, IsProbabilityMeasure (R j)]
    [IsProbabilityMeasure R₀] (π : E → X) (hπ : Continuous π)
    (w : ℕ → E → ℝ) (u : X → ℝ) (hw : ∀ j, Measurable (w j)) (hu : Measurable u)
    (C : ℝ) (hwC : ∀ j e, |w j e| ≤ C) (huC : ∀ x, |u x| ≤ C)
    (hR : S03.WeakLimit R R₀)
    (hG : S03.WeakLimit (fun j => (R j).map fun e => (π e, w j e))
      (R₀.map fun e => (π e, u (π e)))) :
    S03.WeakLimit (fun j => (R j).map fun e => (e, w j e))
      (R₀.map fun e => (e, u (π e))) := by
  let _ : PseudoMetricSpace E := TopologicalSpace.pseudoMetrizableSpacePseudoMetric E
  let _ : PseudoMetricSpace X := TopologicalSpace.pseudoMetrizableSpacePseudoMetric X
  have hπm : Measurable π := hπ.measurable
  have hup : Measurable fun e => u (π e) := hu.comp hπm
  have hgm (j) : Measurable fun e => (e, w j e) := measurable_id.prodMk (hw j)
  have hgm₀ : Measurable fun e => (e, u (π e)) := measurable_id.prodMk hup
  apply weakLimit_of_lipschitz
  rintro f ⟨B, hB⟩ ⟨L, hL⟩
  -- the test is bounded
  have hfc : Continuous f := hL.continuous
  let F : (E × ℝ) →ᵇ ℝ := ⟨⟨f, hfc⟩, B, hB⟩
  have hFi {μ : Measure E} [IsProbabilityMeasure μ] {g : E → ℝ} (hg : Measurable g) :
      Integrable (fun e => f (e, g e)) μ :=
    Integrable.of_bound (hfc.measurable.comp (measurable_id.prodMk hg)).aestronglyMeasurable
      ‖F‖ (ae_of_all _ fun e => F.norm_coe_le_norm (e, g e))
  simp_rw [integral_map (hgm _).aemeasurable hfc.aestronglyMeasurable,
    integral_map hgm₀.aemeasurable hfc.aestronglyMeasurable]
  rw [Metric.tendsto_atTop]
  intro ε hε
  let δ : ℝ := ε / (4 * (L + 1))
  have hL0 : (0 : ℝ) ≤ L := L.coe_nonneg
  have hδ : 0 < δ := by positivity
  have hLδ : L * δ ≤ ε / 4 := by
    have : (L + 1 : ℝ) * δ = ε / 4 := by simp only [δ]; field_simp
    nlinarith
  -- a continuous function close to u in the mean
  have hui : Integrable u (R₀.map π) :=
    Integrable.of_bound hu.aestronglyMeasurable C (ae_of_all _ huC)
  obtain ⟨h, hh, -⟩ := hui.exists_boundedContinuous_integral_sub_le (half_pos hδ)
  have hum : Measurable fun x => ‖u x - h x‖ := (hu.sub h.continuous.measurable).norm
  rw [integral_map hπm.aemeasurable hum.aestronglyMeasurable] at hh
  have hhm : Measurable fun e => h (π e) := h.continuous.measurable.comp hπm
  -- Lipschitz comparison
  have hcmp {μ : Measure E} [IsProbabilityMeasure μ] {g : E → ℝ} (hg : Measurable g)
      (hgC : ∀ e, |g e| ≤ C) :
      |(∫ e, f (e, g e) ∂μ) - ∫ e, f (e, h (π e)) ∂μ| ≤ L * ∫ e, ‖g e - h (π e)‖ ∂μ := by
    rw [← integral_sub (hFi hg) (hFi hhm), ← integral_const_mul]
    refine (abs_integral_le_integral_abs).trans (integral_mono ((hFi hg).sub (hFi hhm)).abs
      (((Integrable.of_bound hg.aestronglyMeasurable C (ae_of_all _ hgC)).sub
        (Integrable.of_bound hhm.aestronglyMeasurable ‖h‖
          (ae_of_all _ fun e => h.norm_coe_le_norm _))).norm.const_mul _) fun e => ?_)
    have := hL.dist_le_mul (e, g e) (e, h (π e))
    rwa [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, Real.dist_eq, Real.dist_eq] at this
  -- the mean distance passes to the limit: a bounded continuous test of the macro graph
  let D : (X × ℝ) →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun z => min ‖z.2 - h z.1‖ (C + ‖h‖)) (by fun_prop) (|C + ‖h‖|) (by
      intro z
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨by
        have h1 := neg_abs_le (C + ‖h‖)
        have h2 := abs_nonneg (C + ‖h‖)
        exact le_min (by linarith [norm_nonneg (z.2 - h z.1)]) h1,
        (min_le_right _ _).trans (le_abs_self _)⟩)
  have hD (e : E) (t : ℝ) (ht : |t| ≤ C) : D (π e, t) = ‖t - h (π e)‖ :=
    min_eq_left ((norm_sub_le _ _).trans (add_le_add ht (h.norm_coe_le_norm _)))
  have h₁ := hG.2.2 D
  simp_rw [integral_map (hπm.prodMk (hw _)).aemeasurable D.continuous.aestronglyMeasurable,
    integral_map (hπm.prodMk hup).aemeasurable D.continuous.aestronglyMeasurable,
    hD _ _ (hwC _ _), hD _ _ (huC _)] at h₁
  -- the continuous test
  let K : E →ᵇ ℝ := F.compContinuous ⟨fun e => (e, h (π e)), by fun_prop⟩
  have h₂ : Tendsto (fun j => ∫ e, f (e, h (π e)) ∂ R j) atTop
      (𝓝 (∫ e, f (e, h (π e)) ∂ R₀)) := hR.2.2 K
  obtain ⟨n₁, hn₁⟩ := Metric.tendsto_atTop.1 h₁ (δ / 2) (half_pos hδ)
  obtain ⟨n₂, hn₂⟩ := Metric.tendsto_atTop.1 h₂ (ε / 4) (by positivity)
  refine ⟨max n₁ n₂, fun j hj => ?_⟩
  have a₁ := hn₁ j ((le_max_left _ _).trans hj)
  have a₂ := hn₂ j ((le_max_right _ _).trans hj)
  have b₁ := hcmp (μ := R j) (hw j) (hwC j)
  have b₂ := hcmp (μ := R₀) hup (fun e => huC _)
  rw [Real.dist_eq] at a₁ a₂ ⊢
  have c₁ : L * ∫ e, ‖w j e - h (π e)‖ ∂ R j ≤ ε / 4 := by
    refine (mul_le_mul_of_nonneg_left ?_ hL0).trans hLδ
    linarith [(abs_lt.1 a₁).2]
  have c₂ : L * ∫ e, ‖u (π e) - h (π e)‖ ∂ R₀ ≤ ε / 4 := by
    refine (mul_le_mul_of_nonneg_left ?_ hL0).trans hLδ
    linarith
  rw [abs_lt] at a₂ ⊢
  rw [abs_le] at b₁ b₂
  constructor <;> linarith [b₁.1, b₁.2, b₂.1, b₂.2, a₂.1, a₂.2]

/-- The finite reference law is a probability law, whatever the local readers are:
the image under a map which is not measurable is a Dirac mass. -/
theorem completedRecordLaw_probability (c : I01.FiniteChartCode) (hc : c.Separable)
    (P : ℝ) (hP : 1 < P) (r : (b : Fin c.blocks) → I01.LocalReading c b) :
    IsProbabilityMeasure (I01.completedRecordLaw c P r) := by
  have := (P562.CompletedReferenceProbability_of c hc P hP).1
  have := P562.blockSeedsLaw_probability
  unfold I01.completedRecordLaw
  infer_instance

theorem clip_bound (d : ℝ≥0∞) (m : ℕ) :
    |(min d ((m : ℝ≥0∞) + 1)).toReal| ≤ (m : ℝ) + 1 := by
  rw [abs_of_nonneg ENNReal.toReal_nonneg]
  have h := ENNReal.toReal_mono (by finiteness : (m : ℝ≥0∞) + 1 ≠ ⊤)
    (min_le_right d ((m : ℝ≥0∞) + 1))
  exact h.trans_eq (by simp [ENNReal.toReal_add])

/-- **The whole content of Gap5, for all data**: no extraction is assumed, only the
separable code, the sizes above one and the completion limit. This statement does not
mention the ST1 selector, so it has the three standard axioms. -/
theorem fullGraph_of_macroGraph {Ω : Type} [MeasurableSpace Ω] (p : I01.PrimaryData Ω)
    (F : I01.LocalReaders) (L : I01.BlockLimits Ω) (c : I01.FiniteChartCode)
    (hc : c.Separable) (bound : ℕ) (N : I01.CompletionLimits c)
    (hN : I01.IsCompletionLimit p F c bound L N) (hp : ∀ j, 1 < p.scale j) (m : ℕ)
    (hG : P563.MacroGraph p F c bound N m) : P563.FullGraph p F c bound N m := by
  have : IsProbabilityMeasure N.reference := hN.1
  have hprob : ∀ j, IsProbabilityMeasure (I01.completedRecordLaw c (p.scale j) (F j c)) :=
    fun j => completedRecordLaw_probability c hc _ (hp j) _
  exact graph_lift (fun j => I01.completedRecordLaw c (p.scale j) (F j c)) N.reference
    Prod.fst continuous_fst ((I01.chartComparison p F c bound N).weight m)
    ((I01.chartComparison p F c bound N).limitWeight m)
    (fun _ => ((Measure.measurable_rnDeriv _ _).min measurable_const).ennreal_toReal)
    ((Measure.measurable_rnDeriv _ _).min measurable_const).ennreal_toReal
    (m + 1) (fun _ _ => clip_bound _ m) (fun _ => clip_bound _ m) hN.2.1 hG

/-- Gap5 is the special case of a common extraction (the hypothesis is not used). -/
theorem Gap5_of : P563.Gap5 :=
  fun _ _ p F L _ c hc bound N hN hp m => fullGraph_of_macroGraph p F L c hc bound N hN hp m

end CriticalFK.P1301
