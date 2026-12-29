import CriticalFK.S21DefsTests
import CriticalFK.S21DefsOriginPlacement
import CriticalFK.S20DefsEntropy
import CriticalFK.S19DefsBadTimes

/-! Interfaces to owner-supplied explorations. These records contain only
observations. In particular, no finite-witness, separation, consumption,
conditional-law or convergence theorem is a field of a record. -/
noncomputable section
open scoped BigOperators ENNReal Topology
open MeasureTheory Filter
namespace CriticalFK.S21

structure HelperObservation where
  placement : ChargePlacement
  horizon : ℕ
  moves : Fin horizon → Fin 2 × ℤ
  filling : ℕ
  center : ℝ
  circumference : ℝ

def HelperObservation.coordinate (o : HelperObservation) (c : Fin 2) :
    Fin o.horizon → ℤ := fun k => if (o.moves k).1 = c then (o.moves k).2 else 0
def HelperObservation.X (o : HelperObservation) (t : ℤ) (c : Fin 2) : ℤ :=
  F10.partialSum (o.coordinate c) t.toNat

/-- Owner-supplied main word, original labeled bases, deterministic aperture
readers and helper observations. This is not a new exploration or a new law. -/
structure WitnessObservation (d : ℕ) where
  main : ℤ → Fin 2 → ℤ
  base : Fin d → ℤ
  helper : Fin d → ℕ → AuxiliaryTag d → HelperObservation

def Obstruction (o : HelperObservation) (side : Fin 2) (width : ℝ) : Prop :=
  F10.recordIn (o.coordinate side)
    (if side = 0 then o.placement.leftDepth else o.placement.rightDepth) width
def OriginTest (o : HelperObservation) (b : Bit) (singular : Bool)
    (s : Scales) (j : ℕ) (C c : ℝ) : Prop :=
  2 * s.r j ≤ o.horizon ∧
  if singular then Singularity o.X 0 (s.r (j + 1)) (c * s.P j) true
  else b.forward = true ∧ PositiveBit o.X 0 b (s.r (j + 1)) (2 * s.r j) (C * s.P (j + 1))

def AuxiliaryTest {d : ℕ} (o : WitnessObservation d) (s : Scales)
    (L C c α : ℝ) (base : Fin d) (i j : ℕ) (a : AuxiliaryTag d) : Prop :=
  let h := o.helper base i a
  match a.kind with
  | .obstruction => LongPlacement h.placement (c * Real.exp (2 * L) * s.P i) ∧
      Obstruction h a.side (C * s.P i)
  | .origin => LongArcPlacement h.placement (c * Real.exp (2 * L) * s.P i) ∧
      |h.placement.originOffset| ≤ α * s.P i ∧
      OriginTest h a.originBit a.originSingular s j C c

/-- A single fixed witness is required on every assigned level. -/
def WitnessHolds {d : ℕ} (o : WitnessObservation d) (s : Scales)
    (L C c α : ℝ) (base : Fin d) (i : ℕ) (levels : Finset ℕ)
    (tag : WitnessTag d) (q : ℤ) : Prop :=
  match tag with
  | .singular => ∀ j ∈ levels,
      Singularity o.main (o.base base) (s.r (j + 1)) (c * s.P j)
  | .twoBits b b' => b ≠ b' ∧ ∀ j ∈ levels,
      PositiveBit o.main (o.base base) b (s.r (j + 1)) (2 * s.r j) (C * s.P (j + 1)) ∧
      PositiveBit o.main (o.base base) b' (s.r (j + 1)) (2 * s.r j) (C * s.P (j + 1))
  | .nearLink a b => 0 ≤ q ∧ (q : ℝ) ≤ s.T ∧
      NearLink o.main (o.base base) q a b (Real.exp (2 * L) * s.r i)
        (Real.exp (Real.sqrt L) * s.P i)
  | .auxiliary b a => ∀ j ∈ levels,
      PositiveBit o.main (o.base base) b (s.r (j + 1)) (2 * s.r j) (C * s.P (j + 1)) ∧
      AuxiliaryTest o s L C c α base i j a
  | .failed => False

def assignedNat (K h i : ℕ) : Finset ℕ :=
  (Finset.range (i + 1)).filter fun j =>
    (i : ℤ) - K < j ∧ (j : ℤ) ≤ (i : ℤ) - 3 - (h : ℤ)

/-- Separation is imposed jointly in the same finite-window extraction.
Repeated bases have no separation obligation. -/
def JointAuxiliarySeparation {d : ℕ} (o : WitnessObservation d) (s : Scales)
    (L c : ℝ) (i : ℕ) (tags : Fin d → WitnessTag d) : Prop :=
  ∀ (a b : Fin d) (bit bit' : Bit) (t t' : AuxiliaryTag d),
    tags a = .auxiliary bit t → tags b = .auxiliary bit' t' →
    s.r i < |(o.base a : ℝ) - o.base b| →
    (o.helper a i t).filling = (o.helper b i t').filling →
    let x := (o.helper a i t).center
    let y := (o.helper b i t').center
    let p := (o.helper a i t).circumference
    c * Real.exp (2 * L) * s.P i ≤ min |x - y| (p - |x - y|)

def ProbeSuccess {d : ℕ} (o : WitnessObservation d) (s : Scales)
    (K h : ℕ) (C c α : ℝ) (i : ℕ) : Prop :=
  ∃ tags : Fin d → WitnessTag d, ∃ q : Fin d → ℤ,
    (∀ a, WitnessHolds o s (s.g * K) C c α a i (assignedNat K h i) (tags a) (q a)) ∧
    JointAuxiliarySeparation o s (s.g * K) c i tags

def probeSet (s : Scales) (aPlus bMinus : ℝ) (K φ : ℕ) : Finset ℕ :=
  (Finset.range (s.J + 1)).filter fun i =>
    aPlus * s.N ≤ s.g * i ∧ s.g * i ≤ bMinus * s.N ∧ i % K = φ
def failedProbes {d : ℕ} (o : WitnessObservation d) (s : Scales)
    (aPlus bMinus : ℝ) (K h φ : ℕ) (C c α : ℝ) : ℕ := by
  classical
  exact ((probeSet s aPlus bMinus K φ).filter fun i =>
    ¬ ProbeSuccess o s K h C c α i).card

/-- Generic explicit input sequence; `T` is the owner's segment budget. -/
structure ScaleSequence where
  exponent : S19.Exponents
  xi : ℝ
  C : ℝ
  pStar : ℕ → ℝ
  p : ℕ → ℕ
  k : ℕ → ℕ
  N : ℕ → ℕ
  T : ℕ → ℝ

def ScaleSequence.scale (a : ScaleSequence) (R n : ℕ) : Scales :=
  ⟨a.T n, R, a.N n, a.exponent.b⟩

/-- Numerical regime from §10.2 and the time normalization from L5.10.
These are explicit external inputs, not conclusions of a node in R21. -/
def ScaleSequence.Admissible (a : ScaleSequence) : Prop :=
  a.exponent.Admissible a.xi ∧ 0 < a.C ∧
  Tendsto a.pStar atTop atTop ∧ Tendsto a.p atTop atTop ∧ Tendsto a.N atTop atTop ∧
  (∀ᶠ n in atTop, S19.TestedRange a.exponent a.C (a.pStar n) (a.p n) (a.k n) (a.N n)) ∧
  Tendsto (fun n => a.T n / ((a.p n : ℝ) / Real.log (a.p n))) atTop
    (𝓝 (Real.pi ^ 2 / 2))

def UniformError (η : ℕ → ℝ) : Prop :=
  (∀ n, 0 ≤ η n) ∧ Tendsto η atTop (𝓝 0)
def SlowStride (s : ℕ → Scales) (K : ℕ → ℕ) : Prop :=
  (∀ n, 0 < K n) ∧ Tendsto K atTop atTop ∧
  Tendsto (fun n => (s n).g * K n / (s n).N) atTop (𝓝 0)

example (d : ℕ) : WitnessTag d := .failed
example {d : ℕ} (o : WitnessObservation d) (s : Scales) (L C c α : ℝ)
    (a : Fin d) (i : ℕ) (js : Finset ℕ) (q : ℤ) :
    ¬ WitnessHolds o s L C c α a i js .failed q := by simp [WitnessHolds]
example (a : ScaleSequence) (R n : ℕ) : (a.scale R n).T = a.T n := rfl

end CriticalFK.S21
