import CriticalFK.S09DefsContours
import CriticalFK.F06Definitions
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.ContinuousMap.Bounded.Basic

/-! Comparison-map readouts. All geometric predicates quantify over whole
closed flags and whole cells, and retain arbitrary vertex degree (pp. 79–82).
The source types are parameters: use ST1.FlagSphere for the finite model. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical
namespace CriticalFK.S09

variable {X : ℕ → Type*} [∀ n, TopologicalSpace (X n)]
variable {Y : Type*} [MetricSpace Y]

/-- Raw incidence and observation data; coverage and convergence are NOT fields. -/
structure ComparisonData (X : ℕ → Type*) [∀ n, TopologicalSpace (X n)]
    (Y : Type*) [MetricSpace Y] where
  flags : ∀ n, ℕ → Set (X n)
  cells : ∀ n, List ℕ → Set (X n)
  limitCell : List ℕ → Set Y
  observation : ∀ n, ℕ → ContourTime → X n
  limitObservation : ℕ → ContourTime → Y
  assignments : ∀ n, X n → Set Y

def AssignmentMesh (d : ComparisonData X Y) : Prop :=
  (∀ n x, (d.assignments n x).Nonempty) ∧
  ∀ ε > 0, ∀ᶠ n in atTop, ∀ f x y,
    x ∈ d.flags n f → y ∈ d.flags n f →
    ∀ a ∈ d.assignments n x, ∀ b ∈ d.assignments n y, dist a b < ε

def FlagMesh (d : ComparisonData X Y) (G : ∀ n, X n → Y) : Prop :=
  ∀ ε > 0, ∀ᶠ n in atTop, ∀ f x y,
    x ∈ d.flags n f → y ∈ d.flags n f → dist (G n x) (G n y) < ε

/-- Uniform upper containment, equivalent to the sequential formulation for
compact targets and nonempty closed matched cells. -/
def CellContainment (d : ComparisonData X Y) (G : ∀ n, X n → Y) : Prop :=
  ∀ a : List ℕ, ∀ ε > 0, ∀ᶠ n in atTop, ∀ x ∈ d.cells n a,
    ∃ z ∈ d.limitCell a, dist (G n x) z < ε

def ObservationComparison (d : ComparisonData X Y) (G : ∀ n, X n → Y) : Prop :=
  ∀ j, ∀ ε > 0, ∀ᶠ n in atTop, ∀ t : ContourTime,
    dist (G n (d.observation n j t)) (d.limitObservation j t) < ε

def AssignmentComparison (d : ComparisonData X Y) (G : ∀ n, X n → Y) : Prop :=
  ∀ ε > 0, ∀ᶠ n in atTop, ∀ x, ∀ z ∈ d.assignments n x,
    dist (G n x) z < ε

def SpatialComparison (d : ComparisonData X Y) (G : ∀ n, X n → Y) : Prop :=
  FlagMesh d G ∧ CellContainment d G ∧ ObservationComparison d G

/-- Finite measures, including their total mass, tested against all bounded
continuous functions. This is also used for finite counting intensities. -/
def FiniteWeakly {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    (μ : ℕ → Measure E) (ν : Measure E) : Prop :=
  (∀ n, IsFiniteMeasure (μ n)) ∧ IsFiniteMeasure ν ∧
  ∀ f : E → ℝ, Continuous f → Bornology.IsBounded (Set.range f) →
    Tendsto (fun n => ∫ x, f x ∂μ n) atTop (𝓝 (∫ x, f x ∂ν))

/-- First acceptable member of a specified countable search family. Existence
and measurability of acceptance are obligations, not hidden choice assumptions. -/
def firstAccept (ok : ℕ → Prop) : Option ℕ :=
  if h : ∃ k, ok k then some (Nat.find h) else none

@[simp] theorem firstAccept_false : firstAccept (fun _ => False) = none := by
  simp [firstAccept]

theorem firstAccept_sound (ok : ℕ → Prop) (k : ℕ)
    (h : firstAccept ok = some k) : ok k := by
  classical
  unfold firstAccept at h
  split_ifs at h with he
  · cases Option.some.inj h
    exact Nat.find_spec he

theorem finiteWeakly_constant {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    (μ : Measure E) [IsFiniteMeasure μ] : FiniteWeakly (fun _ => μ) μ :=
  ⟨fun _ => inferInstance, inferInstance, fun _ _ _ => tendsto_const_nhds⟩

end CriticalFK.S09
