import CriticalFK.P49TripleLaw
import CriticalFK.P49StateMeasurable
import CriticalFK.P46Triples
import CriticalFK.P48MobiusMeasurable

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical ProbabilityTheory
namespace CriticalFK.P49
open ST2 S01

local instance NormalizeMeasurableInstance1 : MetricSpace Sphere := Lib.CurveBorel.sphMetric
local instance NormalizeMeasurableInstance2 : SecondCountableTopology Sphere := Lib.CurveBorel.sph_secondCountable

theorem measurable_normalizingMap_inverse :
    Measurable (fun x : (Fin 3 → Sphere) × Sphere => (normalizingMap x.1).symm x.2) := by
  let F : (Fin 3 → Sphere) × Sphere → (Fin 3 → Sphere) × Sphere :=
    fun x => (x.1, normalizingMap x.1 x.2)
  have hm : Measurable F := measurable_fst.prodMk P48.measurable_normalizingMap
  have hi : Function.Injective F := by
    rintro ⟨p, x⟩ ⟨q, y⟩ he
    have hp : p = q := congrArg Prod.fst he
    subst q
    exact Prod.ext rfl ((normalizingMap p).injective (congrArg Prod.snd he))
  have hh := P11.measurable_epsilon_inverse F hm hi
  have he : (fun x => Classical.epsilon (fun y => F y = x)) =
      fun x => (x.1, (normalizingMap x.1).symm x.2) := by
    funext x
    apply hi
    exact (Classical.epsilon_spec (p := fun y => F y = x)
      ⟨(x.1, (normalizingMap x.1).symm x.2), by
      simp [F]⟩).trans (by simp [F])
  rw [he] at hh
  exact measurable_snd.comp hh

theorem measurable_varying_reembeddedArea {Ω : Type*} [MeasurableSpace Ω]
    (μ : Ω → Measure Sphere) (p : Ω → Fin 3 → Sphere) (hμ : Measurable μ)
    (hp : Measurable p) (hprob : ∀ ω, IsProbabilityMeasure (μ ω)) :
    Measurable (fun ω => (μ ω).map (normalizingMap (p ω)).symm) := by
  let κ : Kernel Ω Sphere := ⟨μ, hμ⟩
  let : IsMarkovKernel κ := ⟨hprob⟩
  let τ := (Kernel.deterministic (id : Ω → Ω) measurable_id) ×ₖ κ
  have hm : Measurable fun x : Ω × Sphere => (normalizingMap (p x.1)).symm x.2 :=
    measurable_normalizingMap_inverse.comp ((hp.comp measurable_fst).prodMk measurable_snd)
  have he (ω : Ω) : (τ.map (fun x => (normalizingMap (p x.1)).symm x.2)) ω =
      (μ ω).map (normalizingMap (p ω)).symm := by
    rw [Kernel.map_apply _ hm, Kernel.prod_apply, Kernel.deterministic_apply,
      Measure.dirac_prod, Measure.map_map hm measurable_prodMk_left]
    rfl
  have hm' : Measurable (fun ω =>
      (τ.map (fun x => (normalizingMap (p x.1)).symm x.2)) ω) :=
    (τ.map (fun x => (normalizingMap (p x.1)).symm x.2)).measurable
  simpa only [he] using hm'

theorem resampledState_aemeasurable {P : Measure (State × (Fin 3 → Sphere))}
    (hd : ∀ᵐ x ∂P, DistinctMarks x.2) :
    AEMeasurable (fun x => resampledState x.1 x.2) P := by
  apply P11.aemeasurable_state_pair
    (P := P)
    (H := fun x : State × (Fin 3 → Sphere) => recoordinate 2 x.1.1 (normalizingMap x.2))
    (μ := fun x : State × (Fin 3 → Sphere) =>
      (x.1.2 : Measure Sphere).map (normalizingMap x.2).symm)
  · exact P46.aemeasurable_normalizing_recoordinate (P := P)
      (fun x : State × (Fin 3 → Sphere) => x.1.1)
      (fun x : State × (Fin 3 → Sphere) => x.2)
      ((show Measurable (fun s : State => s.1) from continuous_fst.measurable).comp
        measurable_fst) measurable_snd hd
  · exact (measurable_varying_reembeddedArea (fun x : State × (Fin 3 → Sphere) => x.1.2)
      Prod.snd (state_area_measurable.comp measurable_fst) measurable_snd
      (fun x => x.1.2.prop)).aemeasurable

theorem tripleMarkedState_aemeasurable_of (h : S01.E2_5) :
    AEMeasurable tripleMarkedState tripleSampleLaw := by
  apply P11.aemeasurable_state_pair
    (P := tripleSampleLaw)
    (H := fun x : ShapeSample × (Fin 3 → Sphere) =>
      recoordinate 2 (criticalCylinderState x.1).1 (normalizingMap x.2))
    (μ := fun x : ShapeSample × (Fin 3 → Sphere) =>
      ((criticalCylinderState x.1).2 : Measure Sphere).map
      (normalizingMap x.2).symm)
  · exact P46.aemeasurable_normalizing_recoordinate
      (P := tripleSampleLaw)
      (fun x : ShapeSample × (Fin 3 → Sphere) => (criticalCylinderState x.1).1)
      (fun x : ShapeSample × (Fin 3 → Sphere) => x.2)
      (((measurable_roundCylinderScalar 2).comp h.1).comp measurable_fst)
      measurable_snd ((tripleSampleLaw_marks_of h).mono fun _ hx => hx.1)
  · apply Measurable.aemeasurable
    apply measurable_varying_reembeddedArea _ Prod.snd _ measurable_snd
      (fun x => (criticalCylinderState x.1).2.prop)
    exact measurable_probability_coe.comp
      (P11.measurable_probabilityVersion.comp
        (((Measure.measurable_map pt measurable_pt).comp h.2.1).comp measurable_fst))

theorem cylinderLimitLaw_probability_of (h : S01.E2_5) :
    IsProbabilityMeasure cylinderLimitLaw := by
  have := tripleSampleLaw_probability_of h
  exact (Measure.isProbabilityMeasure_map_iff
    (tripleMarkedState_aemeasurable_of h)).mpr inferInstance

end CriticalFK.P49
