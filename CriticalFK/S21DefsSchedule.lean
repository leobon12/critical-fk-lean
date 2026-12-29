import CriticalFK.S21DefsAuxiliary
import CriticalFK.S19DefsSpine

/-! A fixed auxiliary schedule under the original balanced-word kernels.
All placement tests stay inside the integral. The transition kernel can retain
arbitrary fresh filling data; only the past is available when placing a test. -/
noncomputable section
open scoped BigOperators ENNReal Topology Classical
open MeasureTheory ProbabilityTheory
namespace CriticalFK.S21

def markedMoves (w : F14.Word) : List (Fin 2 × ℤ) :=
  w.map fun a => ((if a.side = .left then 0 else 1), a.increment)
def augmentWord {n : ℕ} (w : F14.Word) (z : Fin n → Fin 2 × ℤ) :
    Fin n → Fin 2 × ℤ := fun i =>
  ((markedMoves w ++ List.ofFn z)[i.val]?).getD (0, 0)
def augmentedIntegral (p n : ℕ) (F : (Fin n → Fin 2 × ℤ) → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' w : F14.Word, S19.wordMass p w * rawIntegral n (fun z => F (augmentWord w z))

structure PathRequests where
  perimeter : ℕ
  enabled : Bool
  count : Fin 2 → ℕ
  depth : (side : Fin 2) → Fin (count side) → ℝ
  probe : (side : Fin 2) → Fin (count side) → ℕ
  placement : (side : Fin 2) → Fin (count side) → ChargePlacement
  charged : (side : Fin 2) → ℕ → Finset (Fin (count side))
  origins : Finset ℕ
  originBit : ℕ → Bit
  originSingular : ℕ → Bool
  originPlacement : ChargePlacement

def PathRequests.width (q : PathRequests) (s : Scales) (C : ℝ)
    (side : Fin 2) (i : Fin (q.count side)) : ℝ := C * s.P (q.probe side i)
def PathRequests.obstructions (q : PathRequests) (J : ℕ) : ℕ :=
  ∑ side, ∑ j ∈ Finset.range (J + 1), (q.charged side j).card

/-- Geometric placement of a FIXED specification. These are event indicators,
not properties assumed to hold almost surely and not probability estimates. -/
def PathRequests.Placed (q : PathRequests) (s : Scales) (d p₀ Ko Ki : ℕ)
    (C c L M A : ℝ) : Prop :=
  q.enabled = true ∧ 0 < q.perimeter ∧
  (0 < Ko + Ki → p₀ ≤ q.perimeter) ∧
  q.obstructions s.J = Ko ∧ q.origins.card = Ki ∧
  (∀ side, q.count side ≤ 2 * d ∧ Function.Injective (q.depth side) ∧
    ∀ i, q.probe side i ≤ s.J ∧
      M * q.width s C side i < q.depth side i ∧
      LongPlacement (q.placement side i) (c * Real.exp (2 * L) * s.P (q.probe side i))) ∧
  (∀ side j, j ≤ s.J → ∀ i ∈ q.charged side j,
    q.width s C side i ≤ s.P (j + 1) ∧ A * s.P j < q.depth side i ∧
    ∀ k ∈ q.charged side j, i ≠ k → A * s.P j < |q.depth side i - q.depth side k|) ∧
  (∀ j ∈ q.origins, j ≤ s.J ∧ (q.originBit j).forward = true ∧
    q.originPlacement.available = true ∧ q.originPlacement.pending = true ∧
    q.originPlacement.cyclicOrderPreserved = true ∧
    |q.originPlacement.originOffset| ≤ C * s.P (j + 1))

def PathRequests.Tests (q : PathRequests) (s : Scales) (C c : ℝ)
    {n : ℕ} (w : Fin n → Fin 2 × ℤ) : Prop :=
  (∀ side i, F10.recordIn (fun k => if (w k).1 = side then (w k).2 else 0)
    (q.depth side i) (q.width s C side i)) ∧
  ∀ j ∈ q.origins, if q.originSingular j then
    Singularity (wordPath w) 0 (s.r (j + 1)) (c * s.P j) true
  else PositiveBit (wordPath w) 0 (q.originBit j)
    (s.r (j + 1)) (2 * s.r j) (C * s.P (j + 1))

structure AuxiliaryExperiment (H : Type*) [MeasurableSpace H] (n : ℕ) where
  request : ℕ → H → PathRequests
  advance : ℕ → Kernel (H × (Fin n → Fin 2 × ℤ)) H

def auxiliaryScheduleMass {H : Type*} [MeasurableSpace H] {n : ℕ}
    (e : AuxiliaryExperiment H n) (s : Scales) (d p₀ : ℕ)
    (Ko Ki : ℕ → ℕ) (C c L M A : ℝ) : ℕ → ℕ → H → ℝ≥0∞
  | _, 0, _ => 1
  | start, steps + 1, h =>
    if (e.request start h).Placed s d p₀ (Ko start) (Ki start) C c L M A then
      augmentedIntegral (e.request start h).perimeter n fun w =>
        if (e.request start h).Tests s C c w then
          ∫⁻ h', auxiliaryScheduleMass e s d p₀ Ko Ki C c L M A
            (start + 1) steps h' ∂ e.advance start (h, w)
        else 0
    else 0

example {n : ℕ} (z : Fin n → Fin 2 × ℤ) : augmentWord [] z = z := by
  funext i
  simp [augmentWord, markedMoves]
example {H : Type*} [MeasurableSpace H] {n : ℕ} (e : AuxiliaryExperiment H n)
    (s : Scales) (d p : ℕ) (Ko Ki : ℕ → ℕ) (C c L M A : ℝ) (h : H) :
    auxiliaryScheduleMass e s d p Ko Ki C c L M A 0 0 h = 1 := rfl

end CriticalFK.S21
