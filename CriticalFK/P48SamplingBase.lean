import CriticalFK.S01StatementsSampling
import Mathlib.MeasureTheory.Measure.FiniteMeasurePi
import Mathlib.Probability.Kernel.Composition.Prod
import Mathlib.Probability.Independence.InfinitePi

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal Classical ProbabilityTheory
namespace CriticalFK.P48
open S01

instance iidSamples_probability {E : Type} [MeasurableSpace E]
    (k : ℕ) (μ : Measure E) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (iidSamples k μ) := by
  unfold iidSamples
  infer_instance

/-- The weak Borel sigma algebra makes evaluation on Borel sets measurable. -/
theorem measurable_probability_coe {E : Type*} [MetricSpace E]
    [MeasurableSpace E] [BorelSpace E] :
    @Measurable (ProbabilityMeasure E) (Measure E) (borel _) _
      (fun μ => (μ : Measure E)) := by
  let : MeasurableSpace (ProbabilityMeasure E) := borel _
  let : BorelSpace (ProbabilityMeasure E) := ⟨rfl⟩
  apply Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
    ((BorelSpace.measurable_eq (α := E)).trans borel_eq_generateFrom_isClosed)
    isPiSystem_isClosed
  intro s hs
  apply UpperSemicontinuous.measurable
  apply upperSemicontinuous_iff_limsup_le.mpr
  intro μ
  exact ProbabilityMeasure.limsup_measure_closed_le_of_tendsto tendsto_id hs

@[simp] theorem probabilityVersion_coe {E : Type} [MeasurableSpace E] [Inhabited E]
    (μ : Measure E) [hμ : IsProbabilityMeasure μ] :
    (ST2.probabilityVersion μ : Measure E) = μ := by
  have hv : ST2.probabilityVersion μ = (⟨μ, hμ⟩ : ProbabilityMeasure E) :=
    dite_eq_left hμ
  exact congrArg (fun ν : ProbabilityMeasure E => (ν : Measure E)) hv

theorem continuous_iidSamples {E : Type} [MetricSpace E] [CompactSpace E]
    [MeasurableSpace E] [BorelSpace E] [Inhabited E] (k : ℕ) :
    Continuous (fun μ : ProbabilityMeasure E =>
      ST2.probabilityVersion (iidSamples k (μ : Measure E))) := by
  have he (μ : ProbabilityMeasure E) :
      ST2.probabilityVersion (iidSamples k (μ : Measure E)) =
        ProbabilityMeasure.pi (fun _ : Fin k => μ) := by
    apply Subtype.ext
    exact probabilityVersion_coe _
  simp_rw [he]
  exact ProbabilityMeasure.continuous_pi.comp (continuous_pi fun _ => continuous_id)

theorem measurable_iidSamples {E : Type} [MetricSpace E] [CompactSpace E]
    [MeasurableSpace E] [BorelSpace E] [Inhabited E] (k : ℕ) :
    @Measurable (ProbabilityMeasure E) (Measure (Fin k → E)) (borel _) _
      (fun μ => iidSamples k (μ : Measure E)) := by
  let : MeasurableSpace (ProbabilityMeasure E) := borel _
  let : BorelSpace (ProbabilityMeasure E) := ⟨rfl⟩
  let : MeasurableSpace (ProbabilityMeasure (Fin k → E)) := borel _
  let : BorelSpace (ProbabilityMeasure (Fin k → E)) := ⟨rfl⟩
  have h := measurable_probability_coe.comp (continuous_iidSamples (E := E) k).measurable
  simpa only [Function.comp_def, probabilityVersion_coe] using h

theorem iidSamples_avoid {E : Type} [MeasurableSpace E] (μ : Measure E)
    [IsProbabilityMeasure μ] (k : ℕ) (N : Set E) (hN : μ N = 0) :
    ∀ᵐ z ∂iidSamples k μ, ∀ i, z i ∉ N := by
  apply ae_all_iff.mpr
  intro i
  exact (measurePreserving_eval (fun _ : Fin k => μ) i).quasiMeasurePreserving.ae
    (show ∀ᵐ x ∂μ, x ∉ N from compl_mem_ae_iff.mpr hN)

theorem iidSamples_distinct {E : Type} [MetricSpace E] [CompactSpace E] [MeasurableSpace E]
    [BorelSpace E] (μ : Measure E) [IsProbabilityMeasure μ]
    (hμ : ∀ x, μ {x} = 0) (k : ℕ) :
    ∀ᵐ z ∂iidSamples k μ, Function.Injective z := by
  have hind : iIndepFun (fun i : Fin k => fun z : Fin k → E => z i)
      (iidSamples k μ) := iIndepFun_pi (fun _ => measurable_id.aemeasurable)
  have hpair (i j : Fin k) (hij : i ≠ j) :
      ∀ᵐ z ∂iidSamples k μ, z i ≠ z j := by
    have hm := (hind.indepFun hij).map_prod_eq_prod_map_map
      (measurable_pi_apply i).aemeasurable (measurable_pi_apply j).aemeasurable
    have hei := (measurePreserving_eval (fun _ : Fin k => μ) i).map_eq
    have hej := (measurePreserving_eval (fun _ : Fin k => μ) j).map_eq
    change _ = ((Measure.pi (fun _ : Fin k => μ)).map (Function.eval i)).prod
      ((Measure.pi (fun _ : Fin k => μ)).map (Function.eval j)) at hm
    rw [hei, hej] at hm
    have hp : ∀ᵐ p ∂μ.prod μ, p.1 ≠ p.2 := by
      apply (Measure.ae_prod_iff_ae_ae (by measurability)).mpr
      exact Filter.Eventually.of_forall fun x =>
        (show ∀ᵐ y ∂μ, y ≠ x from compl_mem_ae_iff.mpr (hμ x)).mono
          (fun _ h => Ne.symm h)
    rw [← hm] at hp
    exact (ae_map_iff ((measurable_pi_apply i).prodMk (measurable_pi_apply j)).aemeasurable
      (by measurability)).mp hp
  have hh : ∀ᵐ z ∂iidSamples k μ, ∀ i j, i ≠ j → z i ≠ z j :=
    ae_all_iff.mpr fun i => ae_all_iff.mpr fun j =>
      ae_all_iff.mpr fun hij => hpair i j hij
  filter_upwards [hh] with z hz
  exact fun i j h => by_contra (fun hij => hz i j hij h)

end CriticalFK.P48
