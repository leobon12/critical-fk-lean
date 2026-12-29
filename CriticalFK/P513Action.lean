import CriticalFK.P352
import CriticalFK.P46ChartReads
import CriticalFK.S16DefsConformal
import CriticalFK.P48MobiusAlgebra
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap

/-! P513: the action of the homeomorphisms of the sphere on loop collections is jointly
continuous, hence the normalization by three marks is jointly Borel, also at colliding marks. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal Classical
namespace CriticalFK.P513

/-- Homeomorphisms, with the topology of uniform convergence. -/
abbrev HomeoMap := {f : C(ST2.Sphere, ST2.Sphere) // ∃ g : ST2.Sphere ≃ₜ ST2.Sphere, ∀ z, f z = g z}

def toHomeo (f : HomeoMap) : ST2.Sphere ≃ₜ ST2.Sphere := f.property.choose

theorem toHomeo_apply (f : HomeoMap) (z : ST2.Sphere) : toHomeo f z = f.val z :=
  (f.property.choose_spec z).symm

theorem continuous_action :
    Continuous (fun p : HomeoMap × ST3.LoopCollection => ST3.mapCollection (toHomeo p.1) p.2) := by
  rw [continuous_iff_seqContinuous]
  intro u q hu
  have h1 : Tendsto (fun n => (u n).1.val) atTop (𝓝 q.1.val) :=
    (continuous_subtype_val.tendsto _).comp ((continuous_fst.tendsto q).comp hu)
  have h2 : TendstoUniformly (fun n => toHomeo (u n).1) (toHomeo q.1) atTop := by
    have h := ContinuousMap.tendsto_iff_tendstoUniformly.1 h1
    have e (f : HomeoMap) : (toHomeo f : ST2.Sphere → ST2.Sphere) = f.val :=
      funext (toHomeo_apply f)
    simpa only [e] using h
  exact P352.collection_transfer h2 ((continuous_snd.tendsto q).comp hu)

theorem measurable_action :
    Measurable (fun p : HomeoMap × ST3.LoopCollection => ST3.mapCollection (toHomeo p.1) p.2) :=
  continuous_action.measurable

def normalizer (p : Fin 3 → ST2.Sphere) : HomeoMap :=
  ⟨⟨S16.prescribedNormalization p, (S16.prescribedNormalization p).continuous⟩,
    S16.prescribedNormalization p, fun _ => rfl⟩

theorem toHomeo_normalizer (p : Fin 3 → ST2.Sphere) :
    toHomeo (normalizer p) = S16.prescribedNormalization p :=
  Homeomorph.ext fun z => toHomeo_apply (normalizer p) z

theorem measurable_normalizer : Measurable normalizer := by
  refine Measurable.subtype_mk (ContinuousMap.measurable_iff_eval.2 fun z => ?_)
  exact P49.measurable_normalizingMap_inverse.comp (measurable_id.prodMk measurable_const)

/-- The normalized loops are a Borel function of marks and loops, without exceptional marks. -/
theorem measurable_normalizedLoops :
    Measurable (fun p : (Fin 3 → ST2.Sphere) × ST3.LoopCollection =>
      ST3.mapCollection (S16.prescribedNormalization p.1) p.2) := by
  have h := measurable_action.comp
    ((measurable_normalizer.comp measurable_fst).prodMk
      (measurable_snd : Measurable (Prod.snd : (Fin 3 → ST2.Sphere) × ST3.LoopCollection → _)))
  simpa only [Function.comp_def, toHomeo_normalizer] using h

/-- State and loops of a sampled sphere after normalization by its three marks. -/
def normalized (y : (ST2.State × ST3.LoopCollection) × (Fin 3 → ST2.Sphere)) :
    ST2.State × ST3.LoopCollection :=
  (ST2.resampledState y.1.1 y.2, ST3.mapCollection (S16.prescribedNormalization y.2) y.1.2)

theorem measurable_normalized : Measurable normalized :=
  (P46.measurable_resampledState.comp (measurable_fst.fst.prodMk measurable_snd)).prodMk
    (measurable_normalizedLoops.comp (measurable_snd.prodMk measurable_fst.snd))

theorem prescribed_mobius (p : Fin 3 → ST2.Sphere) :
    ST2.IsMobius (S16.prescribedNormalization p) :=
  P48.isMobius_symm _ (P46.normalizingMap_mobius p)

end CriticalFK.P513

#print axioms CriticalFK.P513.measurable_normalized
