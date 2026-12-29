import CriticalFK.S07DefsBranch
import Mathlib.Data.List.Basic
import Mathlib.MeasureTheory.Measure.Prod

noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.S07

abbrev Node := List ℕ

/-- Every map and every measure is in ONE fixed ancestor chart. Empty slots
are absent nodes; no finiteness or shrinking assertion is built into the type. -/
structure TilingRecord where
  present : Node → Bool
  positive : Node → Bool
  perimeter : Node → ℝ
  domain : Node → Set ℂ
  area : Measure ℂ
  discovery : Node → ℕ
  loops : ℕ → Set ℂ

instance : MeasurableSpace TilingRecord := MeasurableSpace.comap
  (fun t => (t.present, t.positive, t.perimeter, t.domain, t.area, t.discovery, t.loops))
  inferInstance

def children (t : TilingRecord) (v : Node) : Set ℕ := {j | t.present (v ++ [j]) = true}

def generationPower (t : TilingRecord) (p : ℝ) (n : ℕ) : ℝ≥0∞ :=
  ∑' v : {v : Node // v.length = n},
    if t.present v.val = true ∧
      (∀ k : ℕ, 0 < k → k ≤ n → t.positive (v.val.take k) = false)
    then ENNReal.ofReal (Real.rpow (t.perimeter v.val) p) else 0

def generationMesh (t : TilingRecord) (n : ℕ) : ℝ≥0∞ :=
  ⨆ v : {v : Node // v.length = n},
    if t.present v.val = true then Metric.ediam (closure (t.domain v.val)) else 0

def ShrinkingTiling (t : TilingRecord) : Prop :=
  (∀ v j, t.present (v ++ [j]) = true → t.present v = true ∧
    closure (t.domain (v ++ [j])) ⊆ closure (t.domain v)) ∧
  (∀ ε > 0, {v | t.present v = true ∧ ENNReal.ofReal ε ≤
    Metric.ediam (closure (t.domain v))}.Finite) ∧
  Tendsto (generationMesh t) atTop (𝓝 0) ∧
  (∀ v, t.present v = true → ∃ N, t.discovery v ≤ N) ∧
  (∀ i, 0 < Metric.ediam (t.loops i) → ∃ v,
    t.present v = true ∧ t.positive v = true ∧ frontier (t.domain v) = t.loops i)

/-- Equality of RESTRICTED ACTUAL MEASURES, not just independent scalar areas. -/
def ExactAreaTiling (t : TilingRecord) : Prop :=
  ∀ v, t.present v = true →
    t.area (frontier (t.domain v)) = 0 ∧
    t.area (t.domain v \ ⋃ j : children t v, t.domain (v ++ [j.val])) = 0 ∧
    t.area.restrict (t.domain v) =
      Measure.sum (fun j : children t v => t.area.restrict (t.domain (v ++ [j.val]))) ∧
    t.area (closure (t.domain v)) =
      ∑' j : children t v, t.area (closure (t.domain (v ++ [j.val])))

/-- The combinatorial compactness lemma is independent of quantum fields.
Its finite-sibling hypothesis is essential for a countably branching tree. -/
def NestedNullTree (C : Node → Set ℂ) : Prop :=
  (∀ v j, C (v ++ [j]) ⊆ C v) ∧
  (∀ v, ∀ ε > 0, {j | ENNReal.ofReal ε ≤ Metric.ediam (C (v ++ [j]))}.Finite) ∧
  (∀ ray : ℕ → ℕ, Tendsto
    (fun n => Metric.ediam (C (List.ofFn (fun i : Fin n => ray i.val)))) atTop (𝓝 0))

def emptyTiling : TilingRecord :=
  ⟨fun _ => false, fun _ => false, fun _ => 0, fun _ => ∅, 0, fun _ => 0, fun _ => ∅⟩
example : generationMesh emptyTiling 0 = 0 := by simp [generationMesh, emptyTiling]
example (p : ℝ) (n : ℕ) : generationPower emptyTiling p n = 0 := by
  simp [generationPower, emptyTiling]

end CriticalFK.S07
