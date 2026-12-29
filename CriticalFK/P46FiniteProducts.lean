import CriticalFK.P48SamplingBase
import CriticalFK.P51Sampling
import Mathlib.MeasureTheory.Measure.GiryMonad

/-! Finite sampling identities, including arbitrary injective subtuples. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal Classical
namespace CriticalFK.P46
open S01

theorem iidSamples_subtuple {E : Type} [MeasurableSpace E]
    (μ : Measure E) [IsProbabilityMeasure μ] {k l : ℕ}
    (t : Fin l → Fin k) (ht : Function.Injective t) :
    (iidSamples k μ).map (fun p i => p (t i)) = iidSamples l μ := by
  have hi : iIndepFun (fun i : Fin k => fun p : Fin k → E => p i)
      (iidSamples k μ) := iIndepFun_pi (fun _ => measurable_id.aemeasurable)
  have he := (hi.precomp ht).map_fun_eq_pi_map
    (fun i => (measurable_pi_apply (t i)).aemeasurable)
  change _ = Measure.pi (fun _ : Fin l => μ)
  rw [he]
  congr 1
  funext i
  exact (measurePreserving_eval (fun _ : Fin k => μ) (t i)).map_eq

theorem iidSamples_map {E F : Type} [MeasurableSpace E] [MeasurableSpace F]
    (μ : Measure E) [IsFiniteMeasure μ] (f : E → F) (hf : Measurable f) (k : ℕ) :
    (iidSamples k μ).map (fun p i => f (p i)) = iidSamples k (μ.map f) :=
  Measure.pi_map_pi (fun _ => hf.aemeasurable)

theorem map_bind_measurable {X Y Z : Type} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] (P : Measure X) (K : X → Measure Y)
    (hK : AEMeasurable K P) (f : Y → Z) (hf : Measurable f) :
    (P.bind K).map f = P.bind (fun x => (K x).map f) := by
  rw [Measure.bind, ← Measure.join_map_map hf]
  rw [AEMeasurable.map_map_of_aemeasurable (Measure.measurable_map f hf).aemeasurable hK]
  rfl

theorem bind_map_measurable {X Y Z : Type} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] (P : Measure X) (f : X → Y) (hf : AEMeasurable f P)
    (K : Y → Measure Z) (hK : Measurable K) :
    (P.map f).bind K = P.bind (fun x => K (f x)) := by
  unfold Measure.bind
  rw [AEMeasurable.map_map_of_aemeasurable hK.aemeasurable hf]
  rfl

theorem iidSamples_split {E : Type} [MeasurableSpace E]
    (μ : Measure E) [SigmaFinite μ] (k l : ℕ) :
    (iidSamples (k + l) μ).map (fun p =>
      ((fun i : Fin k => p (Fin.castAdd l i)),
       (fun i : Fin l => p (Fin.natAdd k i)))) =
      (iidSamples k μ).prod (iidSamples l μ) := by
  convert ((measurePreserving_sumPiEquivProdPi (fun _ : Fin k ⊕ Fin l => μ)).comp
    (measurePreserving_piCongrLeft (fun _ : Fin k ⊕ Fin l => μ)
      finSumFinEquiv.symm)).map_eq using 1
  · congr 1
    funext p
    apply Prod.ext <;> funext i <;>
      simp [MeasurableEquiv.piCongrLeft, MeasurableEquiv.sumPiEquivProdPi,
        Equiv.piCongrLeft, Equiv.piCongrLeft', Equiv.sumPiEquivProdPi]
  · rfl

theorem sampleLaw_subtuple {X E : Type} [MeasurableSpace X] [MeasurableSpace E]
    (P : Measure X) (A : X → Measure E) (hA : Measurable A)
    (hprob : ∀ x, IsProbabilityMeasure (A x)) {k l : ℕ}
    (t : Fin l → Fin k) (ht : Function.Injective t) :
    (P.bind (sampleKernel k A)).map (fun xp => (xp.1, fun i => xp.2 (t i))) =
      P.bind (sampleKernel l A) := by
  letI : ∀ x, IsProbabilityMeasure (A x) := hprob
  have hK := P51.measurable_sampleKernel hA (fun x => (measure_univ (μ := A x)).le) k
  have hm : Measurable (fun xp : X × (Fin k → E) => (xp.1, fun i => xp.2 (t i))) :=
    measurable_fst.prodMk (Measurable.of_eval fun i =>
      (measurable_pi_apply (t i)).comp measurable_snd)
  rw [map_bind_measurable P _ hK.aemeasurable _ hm]
  congr 1
  funext x
  unfold sampleKernel
  rw [Measure.map_map hm measurable_prodMk_left]
  rw [← iidSamples_subtuple (A x) t ht]
  exact (Measure.map_map (f := fun p : Fin k → E => fun i => p (t i))
    (g := fun q : Fin l → E => (x, q)) measurable_prodMk_left
      (Measurable.of_eval fun i => measurable_pi_apply (t i))).symm

theorem sampleLaw_fst {X E : Type} [MeasurableSpace X] [MeasurableSpace E]
    (P : Measure X) (A : X → Measure E) (hA : Measurable A)
    (hprob : ∀ x, IsProbabilityMeasure (A x)) (k : ℕ) :
    (P.bind (sampleKernel k A)).map Prod.fst = P := by
  letI : ∀ x, IsProbabilityMeasure (A x) := hprob
  have hK := P51.measurable_sampleKernel hA (fun x => (measure_univ (μ := A x)).le) k
  rw [map_bind_measurable P _ hK.aemeasurable _ measurable_fst]
  have he (x : X) : (sampleKernel k A x).map Prod.fst = Measure.dirac x := by
    rw [sampleKernel, Measure.map_map measurable_fst measurable_prodMk_left]
    simp [Function.comp_def]
  simp_rw [he]
  exact Measure.bind_dirac

end CriticalFK.P46
