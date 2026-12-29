import CriticalFK.ST3Joint

/-! Total constructions. Their exact-law certificates are conclusions of ST4,
never assumptions hidden inside a selected object. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.ST4

def probabilityOr {E : Type*} [MeasurableSpace E] (e : E)
    (μ : Measure E) : ProbabilityMeasure E :=
  if h : IsProbabilityMeasure μ then ⟨μ, h⟩ else
    ⟨Measure.dirac e, Measure.dirac.isProbabilityMeasure⟩

theorem probabilityOr_exact {E : Type*} [MeasurableSpace E] (e : E)
    (μ : Measure E) (h : IsProbabilityMeasure μ) :
    (probabilityOr e μ : Measure E) = μ := by
  simp [probabilityOr, h]

def constantRandom {E : Type*} [MeasurableSpace E] (e : E) : ST3.RandomElement E where
  Sample := Unit
  sampleMeasurable := ⊤
  probability := ⟨Measure.dirac (), Measure.dirac.isProbabilityMeasure⟩
  value := fun _ => e
  measurable_value := measurable_const

/-- On the certified branch this has the original sample space and value map.
The constant branch makes the definition total without assuming measurability. -/
def realize {Ω : Type} {E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (μ : Measure Ω) (f : Ω → E) (fallback : E) : ST3.RandomElement E :=
  if h : IsProbabilityMeasure μ ∧ Measurable f then
    { Sample := Ω, sampleMeasurable := inferInstance, probability := ⟨μ, h.1⟩,
      value := f, measurable_value := h.2 }
  else constantRandom fallback

theorem realize_law {Ω : Type} {E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (μ : Measure Ω) (f : Ω → E) (fallback : E)
    (h : IsProbabilityMeasure μ ∧ Measurable f) :
    ((realize μ f fallback).law : Measure E) = μ.map f := by
  unfold realize
  rw [dite_eq_left h]
  rfl

def defaultArea : ST3.AreaMeasure :=
  ⟨Measure.dirac OnePoint.infty, Measure.dirac.isProbabilityMeasure⟩

def defaultJoint : ST3.JointWithMesh :=
  (ST3.jointState defaultArea ST3.singletonGraph ST3.emptyCollection, 0)

/-- A total selector for the FULL graph. The defining property quantifies every
sphere pair, and is separately required by `FullGraphExists`. -/
def IsFullGraph (d : C(ST3.Sphere × ST3.Sphere, ℝ)) (K : ST3.DistanceGraph) : Prop :=
  (K : Set ST3.GraphPoint) =
    {p | p.height = Real.toNNReal (d (p.first, p.second))}

def fullGraph (d : C(ST3.Sphere × ST3.Sphere, ℝ)) : ST3.DistanceGraph :=
  if h : ∃ K, IsFullGraph d K then h.choose else ST3.singletonGraph

def FullGraphExists : Prop := ∀ d : C(ST3.Sphere × ST3.Sphere, ℝ),
  ∃ K : ST3.DistanceGraph, IsFullGraph d K

def FullGraphMeasurable : Prop := Measurable fullGraph

theorem fullGraph_spec_of (h : FullGraphExists) (d : C(ST3.Sphere × ST3.Sphere, ℝ)) :
    IsFullGraph d (fullGraph d) := by
  unfold fullGraph
  rw [dite_eq_left (h d)]
  exact (h d).choose_spec

end CriticalFK.ST4
