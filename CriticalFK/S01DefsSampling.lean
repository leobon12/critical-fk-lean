import CriticalFK.S01DefsCylinder
import CriticalFK.ST2Law

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.S01

/-- Finite independent sampling, including the unique empty tuple. -/
def iidSamples {E : Type} [MeasurableSpace E] (k : ℕ) (μ : Measure E) : Measure (Fin k → E) :=
  Measure.pi (fun _ => μ)

def sampleKernel {E X : Type} [MeasurableSpace E] [MeasurableSpace X]
    (k : ℕ) (area : X → Measure E) (x : X) : Measure (X × (Fin k → E)) :=
  (iidSamples k (area x)).map (fun z => (x, z))

def observationSampleLaw (k m : ℕ) (q : ℝ → ℝ) (V : Fin m → Window)
    (ρ : ∀ j, Test (V j)) : Measure ((∀ j, Fld (V j)) × (Fin k → ℂ)) :=
  ((translatedLaw shapeLaw q).bind (sampleKernel k translatedCriticalArea)).map
    (fun x => (jointPin V ρ (translatedCriticalField x.1), x.2))

def observationReference {m : ℕ} (V : Fin m → Window) (ρ : ∀ j, Test (V j)) :
    Measure (∀ j, Fld (V j)) := wholePlaneLaw.map (jointPin V ρ)

def fieldMarginal (P : ST2.Law) : Measure ST2.HMinusOne :=
  (P : Measure ST2.State).map Prod.fst

/-- Exactly the field/area part of ST2's T1 specification, with the same named objects. -/
structure FieldAreaSphereLaw : Prop where
  subcritical_setup : ∀ γ : ℝ, ST2.Subcritical γ → ST2.SubcriticalSetup γ
  convergence : ST2.ConvergesInLaw ST2.subcriticalLaw ST2.Pcrit
  unique_limit : ∀ L : ST2.Law, ST2.ConvergesInLaw ST2.subcriticalLaw L → L = ST2.Pcrit
  nondegenerate : ST2.Nondegenerate ST2.Pcrit
  area : ST2.AreaRealization ST2.Pcrit ST2.criticalArea
  resampling : ST2.ResamplingInvariant ST2.Pcrit

example {E : Type} [MeasurableSpace E] (μ : Measure E) [IsProbabilityMeasure μ] (k : ℕ) :
    (iidSamples k μ) univ = 1 := by unfold iidSamples; exact measure_univ
example {E : Type} [MeasurableSpace E] (μ : Measure E) :
    iidSamples 0 μ = Measure.pi (fun _ : Fin 0 => μ) := rfl
example (P : ST2.Law) : fieldMarginal P = (P : Measure ST2.State).map Prod.fst := rfl

end CriticalFK.S01
