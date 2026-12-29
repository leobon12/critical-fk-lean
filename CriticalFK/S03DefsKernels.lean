import CriticalFK.S03DefsDisks
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Data.Int.Interval

noncomputable section
open MeasureTheory Set
open scoped ENNReal Classical BigOperators
namespace CriticalFK.S03

/-- A central ring is rooted at a link; true is a blue base. -/
abbrev RingWord (k l : ℕ) := {w : Fin (k + l) → Bool //
  (Finset.univ.filter (fun i => w i = true)).card = k}
instance (k l : ℕ) : Fintype (RingWord k l) := inferInstance
instance (k l : ℕ) : MeasurableSpace (RingWord k l) := ⊤

def ringKernel (k l : ℕ) : ℝ := (Nat.choose (k + l) k : ℝ) * (1 / 2) ^ (k + l)
def geometricMass (j : ℕ) : ℝ≥0∞ := (1 / 2) ^ (j + 1)
def ringWordLaw (k l : ℕ) : Measure (RingWord k l) :=
  (Fintype.card (RingWord k l) : ℝ≥0∞)⁻¹ •
    ∑ w : RingWord k l, Measure.dirac w

def independentDisks (k l : ℕ) : Measure (Disk k × Disk l) :=
  (criticalDisk k).prod (criticalDisk l)

def ringFillings (k l : ℕ) : Measure (RingWord k l × (Disk k × Disk l)) :=
  (ringWordLaw k l).prod (independentDisks k l)

/-- Compatible volume is an integer: negative residual values are not truncated. -/
def remainingVolume (n k l : ℕ) : ℤ := 2 * (n : ℤ) - k - l

def volumeConstraint (n k l : ℕ) : Set (Disk k × Disk l) :=
  {D | (diskVolume D.1 : ℤ) + diskVolume D.2 = remainingVolume n k l}

def constrainedPair (n k l : ℕ) : Measure (Disk k × Disk l) :=
  (independentDisks k l).restrict (volumeConstraint n k l)

/-- No assertion about a conditional law at zero constraint mass. -/
def conditionedPair (n k l : ℕ) : Measure (Disk k × Disk l) :=
  ((constrainedPair n k l) univ)⁻¹ • constrainedPair n k l

def constrainedArea (n k l : ℕ) : Measure ℝ :=
  (n : ℝ≥0∞) • (constrainedPair n k l).map (fun D => (diskVolume D.1 : ℝ) / (2 * n))

def constrainedLimit (s : ℝ) : Measure ℝ :=
  (volume.restrict (Icc 0 1)).withDensity (fun y => ENNReal.ofReal (d s y * d s (1-y)))

/-- Kept cases are distinct even when increments coincide. Ties keep the first child. -/
inductive PeelCase
  | bridge (swallowed : ℕ)
  | face (degreeMinusOne : ℕ)
  deriving DecidableEq
instance : Countable PeelCase := Function.Injective.countable (f :=
  fun e => match e with | .bridge i => (false, i) | .face k => (true, k))
  (by intro a b; cases a <;> cases b <;> simp)
instance : MeasurableSpace PeelCase := ⊤

def retainedPerimeter (m : ℕ) : PeelCase → ℕ
  | .bridge i => m - i - 2
  | .face k => m + k - 1

def peelProbability (m : ℕ) : PeelCase → ℝ
  | .bridge i => if 2 * i + 2 ≤ m then
      cStar ^ (-2 : ℤ) * (if 2 * i + 2 = m then 1 else 2) * f i * f (m-i-2) / f m
      else 0
  | .face k => cStar ^ (-2 : ℤ) * gTilde (k+1) * f (m+k-1) / f m

def perimeterKernel (m j : ℕ) : ℝ≥0∞ :=
  ∑' e : PeelCase, if retainedPerimeter m e = j then ENNReal.ofReal (peelProbability m e) else 0

/-- First entry below s within T transitions, with the kernel frozen once hit. -/
def hittingMass (s : ℝ) : ℕ → ℕ → ℝ≥0∞
  | 0, m => if (m : ℝ) < s then 1 else 0
  | T+1, m => if (m : ℝ) < s then 1 else
      ∑' j : ℕ, perimeterKernel m j * hittingMass s T j

def centralWindow (k l : ℕ) : Prop := |(l : ℝ) - k| ≤ (k : ℝ) ^ (3 / 4 : ℝ)
def scaleWindow (a b : ℝ) (n k : ℕ) : Prop := a ≤ k / B n ∧ k / B n ≤ b

/-- The exact two-disk prefactor includes loop fugacity 2 and rerooting 2n/(k+l). -/
def ringPrefactor (n k l : ℕ) : ℝ :=
  4 * n / (k + l : ℕ) * ringKernel k l * f k * f l / normalizedZ n

def expectedRingCount (n k l : ℕ) : ℝ :=
  ringPrefactor n k l * ((constrainedPair n k l) univ).toReal

/-- Absolute discarded counting mass, including the sphere normalization. -/
def ringTail (a b : ℝ) (n : ℕ) : ℝ≥0∞ :=
  ∑' k : ℕ, ∑' l : ℕ, if scaleWindow a b n k ∧ ¬centralWindow k l then
    ENNReal.ofReal (expectedRingCount n k l) else 0

example : ringKernel 0 0 = 1 := by norm_num [ringKernel]
example : geometricMass 0 = 1 / 2 := by norm_num [geometricMass]
example : remainingVolume 1 3 0 = -1 := by norm_num [remainingVolume]
example (m : ℕ) : retainedPerimeter m (.face 1) = m := by simp [retainedPerimeter]
example (m : ℕ) : hittingMass 0 0 m = 0 := by simp [hittingMass]
example (k l : ℕ) : independentDisks k l = (criticalDisk k).prod (criticalDisk l) := rfl
example (n k l : ℕ) : constrainedArea n k l =
    (n : ℝ≥0∞) • (constrainedPair n k l).map (fun D => (diskVolume D.1 : ℝ) / (2*n)) := rfl
end CriticalFK.S03
