import CriticalFK.P1298Model

noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical ENNReal BoundedContinuousFunction
namespace CriticalFK.P1298
open I01

section
attribute [local irreducible] blockPayload blockParameter blockPayloadMeasurable
  blockReadoutMeasurable primaryInputMeasurable primaryNodeMeasurable

theorem tapeAdapter_measurable (c : FiniteChartCode) (b : Fin c.blocks) :
    Measurable (fun t : BlockAtoms c × (Fin c.blocks → BlockSeeds) => (t.1 b, t.2 b)) :=
  ((measurable_pi_apply b).comp measurable_fst).prodMk
    ((measurable_pi_apply b).comp measurable_snd)

theorem blockPair_measurable (hB : I01.BlockReadoutBorel) (c : FiniteChartCode) (P : ℝ)
    (b : Fin c.blocks) (r : LocalReading c b) (hr : Measurable r) :
    Measurable (fun t : BlockAtoms c × (Fin c.blocks → BlockSeeds) =>
      (blockParameter (t.1 b) P, blockPayload (t.1 b) (t.2 b) P r)) :=
  @Measurable.comp (BlockAtoms c × (Fin c.blocks → BlockSeeds)) (BlockAtom c b × BlockSeeds)
    (BlockParameter × BlockPayload) _ _ _ _ _ (hB.1 c b P r hr) (tapeAdapter_measurable c b)

theorem blocksOf_measurable (hB : I01.BlockReadoutBorel) (c : FiniteChartCode) (P : ℝ)
    (r : (b : Fin c.blocks) → LocalReading c b) (hr : ∀ b, Measurable (r b)) :
    Measurable (blocksOf c P r) := by
  have h := fun b => blockPair_measurable hB c P b (r b) (hr b)
  exact (Measurable.of_eval fun b => (h b).fst).prodMk (Measurable.of_eval fun b => (h b).snd)
end

theorem kernelMean_measurable (c : FiniteChartCode) (P : ℝ) (g : Macro → ℝ) :
    Measurable (fun a => kernelMean c P a g) := measurable_of_countable _

theorem kernelMean_le (c : FiniteChartCode) (P : ℝ) (a : BlockAtoms c) (g : Macro → ℝ)
    (C : ℝ) (hC : ∀ s, |g s| ≤ C) : |kernelMean c P a g| ≤ C := by
  have := P562.nuisanceLaw_probability c P a
  have h := norm_integral_le_of_norm_le_const (μ := nuisanceLaw c P a) (C := C)
    (f := fun n => g (macroOf c P (a, n))) (ae_of_all _ fun n => hC _)
  rwa [probReal_univ, mul_one] at h

theorem kernelMean_mono (c : FiniteChartCode) (P : ℝ) (a : BlockAtoms c) (g h : Macro → ℝ)
    (C D : ℝ) (hC : ∀ s, |g s| ≤ C) (hD : ∀ s, |h s| ≤ D) (hgh : ∀ s, g s ≤ h s) :
    kernelMean c P a g ≤ kernelMean c P a h := by
  have := P562.nuisanceLaw_probability c P a
  exact integral_mono (bdd_integrable _ (measurable_of_countable _) C fun n => hC _)
    (bdd_integrable _ (measurable_of_countable _) D fun n => hD _) fun n => hgh _

theorem completedRecord_probability' (hB : I01.BlockReadoutBorel) (c : FiniteChartCode) (P : ℝ)
    (r : (b : Fin c.blocks) → LocalReading c b) (hr : ∀ b, Measurable (r b)) :
    IsProbabilityMeasure (completedRecordLaw c P r) := by
  have := fun b => blockLaw_probability c b P
  have := P562.blockSeedsLaw_probability
  have := P562.nuisanceKernel_markov c P
  have : IsProbabilityMeasure (completedReferenceLaw c P) := by
    change IsProbabilityMeasure (_ ⊗ₘ _); infer_instance
  exact (Measure.isProbabilityMeasure_map_iff
    (P562.recordOf_measurable hB c P r hr).aemeasurable).2 inferInstance

/-- **Disintegration of the finite record.** -/
theorem record_integral (hB : I01.BlockReadoutBorel) (c : FiniteChartCode) (P : ℝ)
    (r : (b : Fin c.blocks) → LocalReading c b) (hr : ∀ b, Measurable (r b))
    (g : Macro → ℝ) (hg : Measurable g) (C : ℝ) (hC : ∀ s, |g s| ≤ C)
    (h : (Fin c.blocks → BlockParameter) × (Fin c.blocks → BlockPayload) → ℝ)
    (hh : Measurable h) (D : ℝ) (hD : ∀ s, |h s| ≤ D) :
    ∫ e, g e.1 * h (recordParams e, recordPayloads e) ∂completedRecordLaw c P r =
      ∫ t, kernelMean c P t.1 g * h (blocksOf c P r t) ∂blockTapeLaw c P := by
  have := fun b => blockLaw_probability c b P
  have := P562.blockSeedsLaw_probability
  have := P562.nuisanceKernel_markov c P
  have hm : Measurable fun e : ChartRecord c =>
      g e.1 * h (recordParams e, recordPayloads e) :=
    (hg.comp measurable_fst).mul (hh.comp
      ((recordParams_continuous c).measurable.prodMk (recordPayloads_continuous c).measurable))
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC (macroOf c P (fun _ => ((⟨⟨fun _ => 0, fun _ i => i.elim0⟩, ⟨fun _ => 0, fun _ => []⟩⟩, 0), fun _ => ⟨0, S03.pointDisk⟩), (0,0,fun _ => []))))
  have hrec := P562.recordOf_measurable hB c P r hr
  have : IsProbabilityMeasure (completedReferenceLaw c P) := by
    change IsProbabilityMeasure (_ ⊗ₘ _); infer_instance
  have hb : ∀ e : ChartRecord c, |g e.1 * h (recordParams e, recordPayloads e)| ≤ C * D :=
    fun e => by rw [abs_mul]; exact mul_le_mul (hC _) (hD _) (abs_nonneg _) hC0
  have hblk := blocksOf_measurable hB c P r hr
  have hi1 : Integrable (fun z => g (recordOf c P r z).1 * h (recordParams (recordOf c P r z),
      recordPayloads (recordOf c P r z)))
      ((completedReferenceLaw c P).prod (Measure.pi fun _ : Fin c.blocks => blockSeedsLaw)) :=
    bdd_integrable _ (hm.comp hrec) _ fun z => hb _
  unfold completedRecordLaw
  rw [integral_map hrec.aemeasurable hm.aestronglyMeasurable, integral_prod_symm _ hi1]
  have hi2 : Integrable (fun t => kernelMean c P t.1 g * h (blocksOf c P r t))
      (blockTapeLaw c P) :=
    bdd_integrable _ (((kernelMean_measurable c P g).comp measurable_fst).mul (hh.comp hblk))
      (C * D) fun t => by
        rw [abs_mul]
        exact mul_le_mul (kernelMean_le c P t.1 g C hC) (hD _) (abs_nonneg _) hC0
  rw [blockTapeLaw] at hi2 ⊢
  rw [integral_prod_symm _ hi2]
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  simp only
  have hw : Measurable fun k : RawChartKey c =>
      g (macroOf c P k) * h (blocksOf c P r (k.1, w)) := measurable_of_countable _
  change ∫ k, g (macroOf c P k) * h (blocksOf c P r (k.1, w)) ∂completedReferenceLaw c P = _
  rw [completedReferenceLaw, Measure.integral_compProd (bdd_integrable _ hw (C*D) fun k => by
    rw [abs_mul]; exact mul_le_mul (hC _) (hD _) (abs_nonneg _) hC0)]
  refine integral_congr_ae (ae_of_all _ fun a => ?_)
  simp only
  rw [S13.kernelOrZero_apply _ (measurable_of_countable _), integral_mul_const]
  rfl

end CriticalFK.P1298
