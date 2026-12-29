import CriticalFK.P11MeasurableScalar
import QLE.ApBasic
import Mathlib.Topology.Metrizable.Urysohn
import Mathlib.Topology.Compactification.OnePoint.Sphere

noncomputable section
open MeasureTheory Set Topology
open scoped Classical
namespace CriticalFK.P11
open ST2

instance : TopologicalSpace.MetrizableSpace Sphere := by
  have hfin : Module.finrank ℝ ℂ + 1 = Fintype.card (Fin 3) := by
    simp [Complex.finrank_real_complex]
  exact (onePointEquivSphereOfFinrankEq hfin).isEmbedding.metrizableSpace

theorem probabilityVersion_eq {X : Type} [MeasurableSpace X] [Inhabited X]
    (μ : Measure X) [h : IsProbabilityMeasure μ] :
    (probabilityVersion μ : Measure X) = μ := by
  unfold probabilityVersion
  unfold ProbabilityMeasure
  rw [dite_eq_left h]
  rfl

theorem measurable_probabilityVersion_giry {X : Type} [MeasurableSpace X] [Inhabited X] :
    @Measurable (Measure X) (ProbabilityMeasure X) _
      (MeasurableSpace.comap Subtype.val inferInstance) probabilityVersion := by
  apply Measurable.subtype_mk
  have he : (fun μ : Measure X => (probabilityVersion μ : Measure X)) =
      fun μ => if IsProbabilityMeasure μ then μ else Measure.dirac default := by
    funext μ
    unfold probabilityVersion
    unfold ProbabilityMeasure
    split_ifs <;> rfl
  change Measurable (fun μ : Measure X => (probabilityVersion μ : Measure X))
  rw [he]
  exact Measurable.ite ProbabilityMeasure.measurableSet_isProbabilityMeasure
    measurable_id measurable_const

theorem measurable_probabilityVersion : Measurable (probabilityVersion (X := Sphere)) := by
  change @Measurable _ _ _ (borel (ProbabilityMeasure Sphere)) _
  rw [← @BorelSpace.measurable_eq _ _ _ (QLE.Ap.borelSpace_of_compact (X := Sphere))]
  exact measurable_probabilityVersion_giry

theorem aemeasurable_state_pair {X : Type*} [MeasurableSpace X] {P : Measure X}
    {H : X → HMinusOne} {μ : X → Measure Sphere}
    (hH : AEMeasurable H P) (hμ : AEMeasurable μ P) :
    AEMeasurable (fun x => (H x, probabilityVersion (μ x)) : X → State) P := by
  let := TopologicalSpace.metrizableSpaceMetric Sphere
  let := TopologicalSpace.metrizableSpaceMetric SphereProbability
  change @AEMeasurable X (HMinusOne × SphereProbability) (borel _) _ _ P
  rw [← @BorelSpace.measurable_eq _ _ _
    (Prod.borelSpace (α := HMinusOne) (β := SphereProbability))]
  exact hH.prodMk (measurable_probabilityVersion.comp_aemeasurable hμ)

end CriticalFK.P11
