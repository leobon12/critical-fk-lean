import CriticalFK.P1298Local
import CriticalFK.F08Operations
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosedProd
import Mathlib.MeasureTheory.Integral.Pi

/-! From the localized identity to the shape of the reference limit. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical ENNReal BoundedContinuousFunction
namespace CriticalFK.P1298
open I01

abbrev BlockPair := BlockParameter × BlockPayload

/-- Finite law of the reading of one block, as an integral over atoms and tapes. -/
theorem pair_integral (hB : I01.BlockReadoutBorel) (c : FiniteChartCode) (P : ℝ)
    (b : Fin c.blocks) (r : LocalReading c b) (hr : Measurable r) (f : BlockPair →ᵇ ℝ) :
    ∫ z, f z ∂referencePairLaw c b P r =
      ∫ a, ∫ u, f (blockParameter a P, blockPayload a u P r) ∂blockSeedsLaw
        ∂referenceBlockLaw c b P := by
  have := blockLaw_probability c b P
  have := P562.blockSeedsLaw_probability
  have hm := hB.1 c b P r hr
  have hf : Measurable f := f.continuous.measurable
  rw [referencePairLaw, integral_map hm.aemeasurable hf.aestronglyMeasurable,
    augmentedReferenceLaw]
  exact integral_prod _ (bdd_integrable _ (hf.comp hm) ‖f‖ fun z => f.norm_coe_le_norm _)

theorem blocks_integral (hB : I01.BlockReadoutBorel) (c : FiniteChartCode) (P : ℝ)
    (r : (b : Fin c.blocks) → LocalReading c b) (hr : ∀ b, Measurable (r b))
    (f : (b : Fin c.blocks) → BlockPair →ᵇ ℝ) :
    ∫ e, ∏ b, f b (e.2 b) ∂completedRecordLaw c P r =
      ∏ b, ∫ z, f b z ∂referencePairLaw c b P (r b) := by
  have := fun b => blockLaw_probability c b P
  have := P562.blockSeedsLaw_probability
  have hm : Measurable fun z : (Fin c.blocks → BlockParameter) × (Fin c.blocks → BlockPayload) =>
      ∏ b, f b (z.1 b, z.2 b) := Finset.measurable_fun_prod _ fun b _ =>
    (f b).continuous.measurable.comp (((measurable_pi_apply b).comp measurable_fst).prodMk
      ((measurable_pi_apply b).comp measurable_snd))
  have hbd : ∀ z : (Fin c.blocks → BlockParameter) × (Fin c.blocks → BlockPayload),
      |∏ b, f b (z.1 b, z.2 b)| ≤ ∏ b, ‖f b‖ := fun z => by
    rw [Finset.abs_prod]
    exact Finset.prod_le_prod₀ (fun b _ => abs_nonneg _) fun b _ => (f b).norm_coe_le_norm _
  have h := record_integral hB c P r hr (fun _ => 1) measurable_const 1 (by simp) _ hm _ hbd
  have hk : ∀ a, kernelMean c P a (fun _ => 1) = 1 := fun a => by
    have := P562.nuisanceLaw_probability c P a
    simp [kernelMean]
  simp only [hk, one_mul] at h
  refine Eq.trans h ?_
  have hi := bdd_integrable (blockTapeLaw c P) (hm.comp (blocksOf_measurable hB c P r hr)) _
    fun t => hbd _
  rw [blockTapeLaw] at hi ⊢
  refine (integral_prod _ hi).trans ?_
  simp_rw [pair_integral hB c P _ (r _) (hr _)]
  rw [← integral_fintype_prod_eq_prod]
  refine integral_congr_ae (ae_of_all _ fun a => ?_)
  exact integral_fintype_prod_eq_prod
    (fun b u => f b (blockParameter (a b) P, blockPayload (a b) u P (r b)))

/-- Products of bounded continuous functions determine a finite law on a finite product. -/
theorem pi_ext {ι : Type} [Fintype ι] {X : ι → Type} [∀ i, TopologicalSpace (X i)]
    [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)] [∀ i, HasOuterApproxClosed (X i)]
    (μ ν : Measure ((i : ι) → X i)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ f : (i : ι) → X i →ᵇ ℝ, ∫ z, ∏ i, f i (z i) ∂μ = ∫ z, ∏ i, f i (z i) ∂ν) :
    μ = ν := by
  have hm : Measurable fun z : (i : ι) → X i => (z, ()) := measurable_id.prodMk measurable_const
  have hf : ∀ (f : (i : ι) → X i →ᵇ ℝ) (g : Unit →ᵇ ℝ), Measurable
      fun p : ((i : ι) → X i) × Unit => (∏ i, f i (p.1 i)) * g p.2 := fun f g =>
    (Finset.measurable_fun_prod _ fun i _ => (f i).continuous.measurable.comp
      ((measurable_pi_apply i).comp measurable_fst)).mul
        (g.continuous.measurable.comp measurable_snd)
  have key : μ.map (fun z => (z, ())) = ν.map (fun z => (z, ())) := by
    refine Measure.ext_of_integral_prod_mul_boundedContinuousFunction fun f g => ?_
    rw [integral_map hm.aemeasurable (hf f g).aestronglyMeasurable,
      integral_map hm.aemeasurable (hf f g).aestronglyMeasurable]
    simp only [integral_mul_const, h f]
  have h2 := congrArg (fun ρ => ρ.map Prod.fst) key
  simp only [Measure.map_map measurable_fst hm] at h2
  simpa [Function.comp_def, Measure.map_id'] using h2

/-- The limiting blocks are independent with their own reference laws. -/
theorem limit_blocks (hB : I01.BlockReadoutBorel) (c : FiniteChartCode) (P : ℕ → ℝ)
    (ρ : ℕ → (b : Fin c.blocks) → LocalReading c b) (hρ : ∀ j b, Measurable (ρ j b))
    (ν : Fin c.blocks → Measure BlockPair) (hν : ∀ b, IsProbabilityMeasure (ν b))
    (hlim : ∀ b, S03.WeakLimit (fun j => referencePairLaw c b (P j) (ρ j b)) (ν b))
    (R : Measure (ChartRecord c)) (hRp : IsProbabilityMeasure R)
    (hR : S03.WeakLimit (fun j => completedRecordLaw c (P j) (ρ j)) R) :
    R.map Prod.snd = Measure.pi ν := by
  have : IsProbabilityMeasure (R.map (Prod.snd : ChartRecord c → _)) :=
    (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).2 inferInstance
  refine pi_ext _ _ fun f => ?_
  have hm : Measurable fun z : Fin c.blocks → BlockPair => ∏ b, f b (z b) :=
    Finset.measurable_fun_prod _ fun b _ =>
      (f b).continuous.measurable.comp (measurable_pi_apply b)
  rw [integral_map measurable_snd.aemeasurable hm.aestronglyMeasurable,
    integral_fintype_prod_eq_prod (fun b z => f b z)]
  let G : ChartRecord c →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun e => ∏ b, f b (e.2 b))
    (continuous_finsetProd _ fun b _ => (f b).continuous.comp
      ((continuous_apply b).comp continuous_snd)) (∏ b, ‖f b‖) (fun e => by
      rw [Real.norm_eq_abs, Finset.abs_prod]
      exact Finset.prod_le_prod₀ (fun b _ => abs_nonneg _) fun b _ => (f b).norm_coe_le_norm _)
  have h1 := hR.2.2 G
  have h2 : Tendsto (fun j => ∏ b, ∫ z, f b z ∂referencePairLaw c b (P j) (ρ j b)) atTop
      (𝓝 (∏ b, ∫ z, f b z ∂ν b)) :=
    tendsto_finsetProd _ fun b _ => (hlim b).2.2 (f b)
  exact tendsto_nhds_unique h1 (h2.congr fun j => (blocks_integral hB c (P j) (ρ j) (hρ j) f).symm)

/-- **The conditional kernel**, given the parameter support and positive nuisance durations. -/
theorem shape_kernel (hB : I01.BlockReadoutBorel) (c : FiniteChartCode)
    (hratio : RatioLimit c) (hdisc : DiscrepancyVanishes c) (hsupp : BlocksSupported c)
    (P : ℕ → ℝ) (hP : Tendsto P atTop atTop)
    (ρ : ℕ → (b : Fin c.blocks) → LocalReading c b) (hρ : ∀ j b, Measurable (ρ j b))
    (ν : Fin c.blocks → Measure BlockPair) (hν : ∀ b, IsProbabilityMeasure (ν b))
    (hlim : ∀ b, S03.WeakLimit (fun j => referencePairLaw c b (P j) (ρ j b)) (ν b))
    (R : Measure (ChartRecord c)) (hRp : IsProbabilityMeasure R)
    (hR : S03.WeakLimit (fun j => completedRecordLaw c (P j) (ρ j)) R)
    (hpos : ∀ᵐ e ∂ R, ∀ i : Fin c.key.schema.sweeps, ¬ c.sweepRetained i.val →
      0 < e.1.1.2.1 i.val)
    (hs : ∀ b, Measurable (scaleParameter c b))
    (hpar : ∀ᵐ e ∂ R, ∀ b, (e.2 b).1 = scaleParameter c b e.1.1) :
    R.map (fun e => (e.1, fun b => (e.2 b).2)) =
      (R.map Prod.fst) ⊗ₘ
        (F08.priorKernel ν (scaleParameter c) hs).comap Prod.fst measurable_fst := by
  let κ := F08.priorKernel ν (fun b (x : Fin c.blocks → BlockParameter) => x b)
    (fun b => measurable_pi_apply b)
  have hx := (recordParams_continuous c).measurable
  have hu := (recordPayloads_continuous c).measurable
  have hκ : R.map (fun e => (recordParams e, recordPayloads e)) = (R.map recordParams) ⊗ₘ κ := by
    have h1 : R.map (fun e => (recordParams e, recordPayloads e)) =
        (Measure.pi ν).map (fun z => ((fun i => (z i).1), fun i => (z i).2)) := by
      rw [← limit_blocks hB c P ρ hρ ν hν hlim R hRp hR, Measure.map_map _ measurable_snd]
      · rfl
      · exact (Measurable.of_eval fun b => (measurable_pi_apply b).fst).prodMk
          (Measurable.of_eval fun b => (measurable_pi_apply b).snd)
    have h2 := h1.trans (F08.independent_pairs ν)
    have h3 : R.map recordParams = Measure.pi fun i => (ν i).fst := by
      have := congrArg Measure.fst h2
      rwa [Measure.fst_compProd, Measure.fst, Measure.map_map measurable_fst (hx.prodMk hu)] at this
    rw [h2, h3]
  have hk := kernel_of_localized R (Prod.fst : ChartRecord c → Macro) recordParams recordPayloads
    measurable_fst hx hu κ hκ (durationCut c) (fun m => (durationCut_continuous c m).measurable)
    (durationCut_mem c) (by
      filter_upwards [hpos] with e he
      exact durationCut_tendsto c e.1 he)
    (localized_limit hB c hratio hdisc hsupp P hP ρ hρ R hRp hR)
  have hsx : Measurable (fun e : ChartRecord c => (e.1, recordParams e)) :=
    measurable_fst.prodMk hx
  have h4 := F08.map_condition (R.map fun e => (e.1, recordParams e))
    (κ.comap Prod.snd measurable_snd) Prod.fst measurable_fst
    ((F08.priorKernel ν (scaleParameter c) hs).comap Prod.fst measurable_fst) (by
      have hms : MeasurableSet {z : Macro × (Fin c.blocks → BlockParameter) |
          ∀ b, z.2 b = scaleParameter c b z.1.1} := by
        rw [ofPred_forall]
        exact MeasurableSet.iInter fun b => measurableSet_eq_fun
          ((measurable_pi_apply b).comp measurable_snd) ((hs b).comp measurable_fst.fst)
      have : ∀ᵐ z ∂(R.map fun e => (e.1, recordParams e)),
          ∀ b, z.2 b = scaleParameter c b z.1.1 := (ae_map_iff hsx.aemeasurable hms).2 hpar
      filter_upwards [this] with z hz
      simp only [κ, Kernel.comap_apply, F08.priorKernel, F08.piKernel_apply, hz])
  rw [← hk] at h4
  have e1 := Measure.map_map (μ := R) (g := fun z : (Macro × (Fin c.blocks → BlockParameter)) ×
    (Fin c.blocks → BlockPayload) => (z.1.1, z.2)) (measurable_fst.fst.prodMk measurable_snd)
    (hsx.prodMk hu)
  have e2 := Measure.map_map (μ := R) (g := (Prod.fst : Macro × _ → Macro)) measurable_fst hsx
  exact e1.symm.trans (h4.trans (by rw [e2]; rfl))

end CriticalFK.P1298
