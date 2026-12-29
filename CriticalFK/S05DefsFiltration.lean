import CriticalFK.S05DefsRun

/-! Law-dependent usual augmentation. All subsets of outer-measure-zero
sets are adjoined before taking right limits. The stopped sigma-algebra is
defined by the stopping-event test, not by embedded geometry. -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.S05

def nullCompletion {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (m : MeasurableSpace Ω) : MeasurableSpace Ω :=
  m ⊔ MeasurableSpace.generateFrom {A | P A = 0}

def completedLengthPast (P : Measure E) (t : ℝ≥0) : MeasurableSpace E :=
  ⨅ u : {u : ℝ≥0 // t < u}, nullCompletion P (lengthPast u.val)

def IsCompletedLengthStop (P : Measure E) (τ : E → ℝ≥0) : Prop :=
  ∀ t, MeasurableSet[completedLengthPast P t] {e | τ e ≤ t}

def completedStopPast (P : Measure E) (τ : E → ℝ≥0) : MeasurableSpace E :=
  MeasurableSpace.generateFrom {A | ∀ t,
    MeasurableSet[completedLengthPast P t] (A ∩ {e | τ e ≤ t})}

def enlargedGeometricPast {F : Type} [MeasurableSpace F]
    (P : Measure F) (κ : ℝ) (t : ℝ≥0) : MeasurableSpace (F × Geometry) :=
  ⨅ u : {u : ℝ≥0 // t < u}, nullCompletion (P.prod (branchLaw κ))
    (MeasurableSpace.prod inferInstance (geometricPast u.val))

example {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω) (m : MeasurableSpace Ω) :
    m ≤ @nullCompletion Ω mΩ P m := le_sup_left

end CriticalFK.S05
