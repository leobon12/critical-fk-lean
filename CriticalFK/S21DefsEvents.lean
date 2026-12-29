import CriticalFK.S21DefsAuxiliary
import CriticalFK.S08DefsSlots

noncomputable section
open scoped BigOperators ENNReal Topology Classical
open MeasureTheory Filter
namespace CriticalFK.S21

/-- The exact finite-window input to the slow diagonal. It is a property of
the owner-supplied lifted observation law, to be obtained from L10.12/P10.13;
it does not assert a growing window or a sparse-lattice conclusion. -/
def TypicalFiniteTests {Ω : Type*} [MeasurableSpace Ω]
    (Q : ℕ → Measure Ω) (o : ℕ → Ω → WitnessObservation d) (s : ℕ → Scales)
    (aPlus bMinus C c : ℝ) (h : ℕ) : Prop :=
  ∀ K : ℕ, 0 < K → ∀ α : ℝ, 0 < α →
    (∀ n i, MeasurableSet {ω | ProbeSuccess (o n ω) (s n) K h C c α i}) ∧
    Tendsto (fun n =>
      (∑ i ∈ probeSet (s n) aPlus bMinus 1 0,
        Q n {ω | ¬ ProbeSuccess (o n ω) (s n) K h C c α i}) /
          ((probeSet (s n) aPlus bMinus 1 0).card : ℝ≥0∞)) atTop (𝓝 0)

def FreshOriginal (initial : S08.SlotFrame) : S08.SlotInstruction → Prop
  | .bridge _ _ _ => True
  | .face _ _ replacements _ => ∀ z ∈ replacements, z ∉ initial.slots
def Consumes (next : S08.SlotFrame) (z : ℕ) : S08.SlotInstruction → Prop
  | .bridge _ _ paired => next.active = z ∨ paired = z
  | .face _ _ _ _ => next.active = z

/-- The actual code event, not an assumed row-probability estimate. A row
compares endpoint HEIGHTS (`h` or `b`, the stored coordinates being `h, -b`);
the walls are in the outward stored coordinates. -/
def RowsHold {n m : ℕ} (X : ℤ → Fin 2 → ℤ) (D : EqualityData n m) : Prop :=
  ∀ e, let a := D.row e
    |(endpointHeight X (D.leaves.time a.source) a.sourceCoord : ℝ) -
      endpointHeight X (D.leaves.time a.target) a.targetCoord| ≤ a.width ∧
    ∀ t : ℤ, min (D.leaves.time a.source) (D.leaves.time a.target) ≤ t →
      t ≤ max (D.leaves.time a.source) (D.leaves.time a.target) →
      (X (D.leaves.time a.source) a.sourceCoord : ℝ) - a.width ≤ X t a.sourceCoord ∧
      (X (D.leaves.time a.target) a.targetCoord : ℝ) - a.width ≤ X t a.targetCoord

def coveredAt (s : Scales) (aPlus bMinus : ℝ) (K h φ : ℕ)
    (failed : Finset ℕ) (j : ℕ) : Bool :=
  decide (∃ i ∈ probeSet s aPlus bMinus K φ, i ∉ failed ∧ j ∈ assignedNat K h i)

example (initial : S08.SlotFrame) (side : F14.Side) (j p : ℕ) :
    FreshOriginal initial (.bridge side j p) := trivial

end CriticalFK.S21
