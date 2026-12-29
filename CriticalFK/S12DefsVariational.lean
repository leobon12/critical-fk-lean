import CriticalFK.S12DefsObservations
import CriticalFK.S15DefsExtremal

/-! Variational buffered observations reuse S15's extremal length verbatim.
For finite maps X is the owner's flag sphere with its Euclidean flag metric
and unnormalized triangle area, not a continuum boundary quotient. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology Classical
namespace CriticalFK.S12

def curveRead {X : Type*} [TopologicalSpace X] (γ : S15.Curve X) (t : ℝ) : X :=
  if h : t ∈ Icc 0 1 then γ ⟨t, h⟩ else γ ⟨0, by simp⟩

def BufferedTest.curves {X : Type*} [TopologicalSpace X]
    (t : BufferedTest X) : Set (S15.Curve X) := {γ | t.Accepts (curveRead γ)}

def polyhedralObservation {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (area : Measure X) (t : BufferedTest X) : ℝ≥0∞ := S15.extremalLength area t.curves

structure VariationalArray (X : ℕ → Type*) [∀ n, TopologicalSpace (X n)]
    [∀ n, MeasurableSpace (X n)] where
  area : (n : ℕ) → Measure (X n)
  family : (n : ℕ) → ℕ → ℕ → Set (S15.Curve (X n))

def VariationalArray.value {X} [∀ n, MetricSpace (X n)] [∀ n, MeasurableSpace (X n)]
    [∀ n, BorelSpace (X n)] (a : VariationalArray X) (n q k : ℕ) : ℝ≥0∞ :=
  S15.extremalLength (a.area n) (a.family n q k)

def VariationalArray.lowerProfile {X} [∀ n, MetricSpace (X n)] [∀ n, MeasurableSpace (X n)]
    [∀ n, BorelSpace (X n)] (a : VariationalArray X) (q : ℕ) : ℝ≥0∞ :=
  ⨆ k, Filter.liminf (fun n => a.value n q k) atTop

def VariationalArray.upperProfile {X} [∀ n, MetricSpace (X n)] [∀ n, MeasurableSpace (X n)]
    [∀ n, BorelSpace (X n)] (a : VariationalArray X) (q : ℕ) : ℝ≥0∞ :=
  ⨆ k, Filter.limsup (fun n => a.value n q k) atTop

def CofinalVariational {X} [∀ n, TopologicalSpace (X n)] [∀ n, MeasurableSpace (X n)]
    (a b : VariationalArray X) : Prop :=
  a.area = b.area ∧
  (∀ q k, ∃ l, ∀ᶠ n in atTop, b.family n q l ⊆ a.family n q k) ∧
  (∀ q k, ∃ l, ∀ᶠ n in atTop, a.family n q l ⊆ b.family n q k)

example {X : Type*} [TopologicalSpace X] (γ : S15.Curve X) :
    curveRead γ 0 = γ ⟨0, by simp⟩ := by simp [curveRead]
example {X} [∀ n, TopologicalSpace (X n)] [∀ n, MeasurableSpace (X n)]
    (a : VariationalArray X) : CofinalVariational a a :=
  ⟨rfl, fun _ k => ⟨k, Eventually.of_forall (fun _ => Subset.rfl)⟩,
    fun _ k => ⟨k, Eventually.of_forall (fun _ => Subset.rfl)⟩⟩

end CriticalFK.S12
