import CriticalFK.S48StatementsFan
import CriticalFK.P189Borel
import CriticalFK.P142Measurable
import Mathlib.Probability.Kernel.Representation
import Mathlib.Probability.Kernel.CondDistrib

/-! P652: disintegration of the tree sample by its disk and target. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Classical unitInterval
namespace CriticalFK.P652
open S48

lemma standard_loopDisk : StandardBorelSpace LoopDisk := by
  have := P189.finite_standard (X := ℂ)
  have : StandardBorelSpace S04.StripField := LQGMetric.standardBorelSpace_distOn _
  have : PolishSpace ST3.LoopCollection := ST3.collection_polish
  exact inferInstanceAs (StandardBorelSpace
    (((S04.StripField × FiniteMeasure ℂ × FiniteMeasure ℂ) × ℂ) × ST3.LoopCollection))

variable {Ω : Type} [MeasurableSpace Ω] {T : TreeSpace Ω}

lemma measurable_ask (hT : IsDiskTree T) : Measurable (ask T) :=
  hT.2.1.prodMk ((P142.measurable_side .left 0).comp hT.2.2.1)

/-- There is a Markov version of the conditional law of the complete sample. -/
theorem exists_redraw [StandardBorelSpace Ω] (hT : IsDiskTree T) :
    ∃ κ : Kernel (LoopDisk × ℝ) Ω, IsRedraw T κ := by
  have : IsProbabilityMeasure T.law := hT.1
  have : Nonempty Ω := nonempty_of_isProbabilityMeasure T.law
  refine ⟨condDistrib id (ask T) T.law, inferInstance, ?_⟩
  exact (compProd_map_condDistrib (measurable_ask hT).aemeasurable
    measurable_id.aemeasurable).symm

/-- Sampling the redraw kernel uses one independent uniform variable. -/
theorem redraw_noise [StandardBorelSpace Ω] (hT : IsDiskTree T)
    {κ : Kernel (LoopDisk × ℝ) Ω} (hκ : IsRedraw T κ) :
    ∃ f : (LoopDisk × ℝ) → I → Ω, Measurable (Function.uncurry f) ∧
      ∀ q, volume.map (f q) = κ q := by
  have : IsProbabilityMeasure T.law := hT.1
  have : Nonempty Ω := nonempty_of_isProbabilityMeasure T.law
  have : IsMarkovKernel κ := hκ.1
  exact Kernel.exists_measurable_map_eq_unitInterval κ

/-- A redraw retains the disk and target on almost every relevant fibre. -/
theorem redraw_fibre (hT : IsDiskTree T) {κ : Kernel (LoopDisk × ℝ) Ω}
    (hκ : IsRedraw T κ) :
    ∀ᵐ q ∂T.law.map (ask T), ∀ᵐ ω ∂κ q, ask T ω = q := by
  have := standard_loopDisk
  let := upgradeStandardBorel LoopDisk
  have : IsProbabilityMeasure T.law := hT.1
  have : IsMarkovKernel κ := hκ.1
  have hm := measurable_ask hT
  have he : MeasurableSet {p : (LoopDisk × ℝ) × Ω | ask T p.2 = p.1} :=
    measurableSet_eq_fun (hm.comp measurable_snd) measurable_fst
  have : IsProbabilityMeasure (T.law.map (ask T)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_ask hT).aemeasurable).2 hT.1
  refine Measure.ae_ae_of_ae_compProd (p := fun p => ask T p.2 = p.1) ?_
  rw [← hκ.2]
  exact (ae_map_iff (hm.prodMk measurable_id).aemeasurable he).2
    (Filter.Eventually.of_forall fun _ => rfl)

/-- Null exceptional samples remain null after almost every redraw. -/
theorem redraw_ae (hT : IsDiskTree T) {κ : Kernel (LoopDisk × ℝ) Ω}
    (hκ : IsRedraw T κ) {P : Ω → Prop} (hP : ∀ᵐ ω ∂T.law, P ω) :
    ∀ᵐ q ∂T.law.map (ask T), ∀ᵐ ω ∂κ q, P ω := by
  have : IsProbabilityMeasure T.law := hT.1
  have : IsMarkovKernel κ := hκ.1
  have : IsProbabilityMeasure (T.law.map (ask T)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_ask hT).aemeasurable).2 hT.1
  refine Measure.ae_ae_of_ae_compProd (p := fun p => P p.2) ?_
  rw [← hκ.2]
  have hs : (T.law.map (fun ω => (ask T ω, ω))).map Prod.snd = T.law := by
    have hm : Measurable fun ω => (ask T ω, ω) := (measurable_ask hT).prodMk measurable_id
    rw [Measure.map_map measurable_snd hm]
    exact Measure.map_id
  rw [← hs] at hP
  exact ae_of_ae_map measurable_snd.aemeasurable hP

end CriticalFK.P652

#print axioms CriticalFK.P652.exists_redraw
#print axioms CriticalFK.P652.redraw_fibre
