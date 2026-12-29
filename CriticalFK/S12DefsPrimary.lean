import GMCTilings.Skorokhod.Topology
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-! Countable primary readout, p.109. The address is a code, not a second
definition of a canonical caller or its birth (owned by S11). Path coordinates
have the existing local J1 Borel structure. Missing nodes use `none`. -/
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal
namespace CriticalFK.S12

abbrev Address := List ℕ
instance : MeasurableSpace Address := ⊤
abbrev SidePath := GMCTilings.CadlagPath 2

/-- Birth identifier, sign/orientation, fresh source fraction, lifetime, area,
side path, boundary labels and paired cyclic occurrence order. Ambient points
and the priority used to enumerate dense targets are deliberately absent. -/
abbrev PrimaryNode :=
  ℕ × Bool × Bool × ℝ × ℝ≥0∞ × ℝ≥0∞ × SidePath ×
    (ℕ → Unit ⊕ ℝ) × (ℕ → Unit ⊕ ℕ)

abbrev PrimaryInput := Address → Unit ⊕ PrimaryNode

def emptyPrimary : PrimaryInput := fun _ => .inl ()

/-- Projection from any owner's exploration carrier; existence and Borel
properties of the actual exploration are stated separately. -/
def primaryInput {Ω : Type*} (node : Ω → Address → Unit ⊕ PrimaryNode)
    (ω : Ω) : PrimaryInput := node ω

def primaryLaw {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (node : Ω → Address → Unit ⊕ PrimaryNode) : Measure PrimaryInput :=
  μ.map (primaryInput node)

/-- Uniform source fraction is only drawn at nonempty births. The birth-to-seed
map is supplied by S11, so revisiting a birth reuses the same source. -/
def sourceFraction (pool : ℕ → ℝ) (birth : ℕ) (perimeter : ℝ) : Option ℝ :=
  if 0 < perimeter then some (pool birth) else none

def PrefixClosed (T : PrimaryInput) : Prop :=
  ∀ a j, (∃ x, T (a ++ [j]) = .inr x) → ∃ x, T a = .inr x

def DenseOrdinaryTargets (ordinary : Address → Set ℝ)
    (targets : Address → ℕ → ℝ) : Prop :=
  (∀ a n, targets a n ∈ ordinary a ∩ Ioo 0 1) ∧
  ∀ a u v, 0 ≤ u → u < v → v ≤ 1 → ∃ n, targets a n ∈ Ioo u v

/-- Weak convergence on the specified topology, including constant functions.
For primary input this is the product topology with J1 path coordinates. -/
def WeakLimit {X : Type*} [MeasurableSpace X] [TopologicalSpace X]
    (μ : ℕ → Measure X) (ν : Measure X) : Prop :=
  ∀ f : X → ℝ, Continuous f → Bornology.IsBounded (range f) →
    Tendsto (fun n => ∫ x, f x ∂μ n) atTop (𝓝 (∫ x, f x ∂ν))

/-- The remaining cells after a finite explored address set. Local finiteness
of large siblings is a separate theorem, not part of this definition. -/
def UniformCellMesh {X : Type*} [PseudoMetricSpace X]
    (cell : Address → Set X) (unexamined : Finset Address → Set Address) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ A : Finset Address,
    ∀ a ∈ unexamined A, Metric.diam (cell a) < ε

example : PrefixClosed emptyPrimary := by simp [PrefixClosed, emptyPrimary]
example (pool : ℕ → ℝ) (b : ℕ) : sourceFraction pool b 0 = none := by
  simp [sourceFraction]
example (pool : ℕ → ℝ) (b : ℕ) : sourceFraction pool b 1 = some (pool b) := by
  simp [sourceFraction]
example : Measurable emptyPrimary := measurable_const

end CriticalFK.S12
