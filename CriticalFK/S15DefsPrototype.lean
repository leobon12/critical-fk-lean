import CriticalFK.S15DefsShells
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Probability.Kernel.Basic

/-! Fixed prototype choices and canonical lower quantiles, pp. 142–143.
The experiment's source measure and its comparison tests are supplied by S13/S12;
normalization, first-success choice, fallback and quantile conventions belong here. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal Classical
namespace CriticalFK.S15

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Total finite-weight normalization. Probability and equivalence are conclusions
only when the weight is measurable, positive a.e., and has positive finite integral. -/
def weightedPrototype (μ : Measure Ω) (w : Ω → ℝ≥0∞) : Measure Ω :=
  (∫⁻ ω, w ω ∂μ)⁻¹ • μ.withDensity w

/-- First successful countable smooth-annulus comparison. `none` is the explicit
comparison-failure value, not a degenerate geometric annulus. -/
def firstCandidate (valid : ℕ → Prop) : Option ℕ :=
  if h : ∃ k, valid k then some (Nat.find h) else none

def prototypeMeasurement (valid : ℕ → Prop) (cost : ℕ → ℝ≥0∞) : ℝ≥0∞ :=
  match firstCandidate valid with
  | some k => cost k
  | none => 1

/-- No probability, positivity or measurability theorem is stored in this record. -/
structure Prototype (Ω : Type*) [MeasurableSpace Ω] where
  sourceLaw : Measure Ω
  inputWeight : Ω → ℝ≥0∞
  comparison : ℕ → Ω → ℕ → Prop
  annulusEL : ℕ → Ω → ℕ → ℝ≥0∞

def Prototype.law (p : Prototype Ω) : Measure Ω :=
  weightedPrototype p.sourceLaw p.inputWeight

def Prototype.measurement (p : Prototype Ω) (j : ℕ) (ω : Ω) : ℝ≥0∞ :=
  prototypeMeasurement (p.comparison j ω) (p.annulusEL j ω)

/-- Real lower quantile. Empty/unbounded cases use Lean's total real infimum;
the positivity and finiteness theorem gives its intended branch for 0<ε<1. -/
def lowerQuantile (P : Measure Ω) (Z : Ω → ℝ≥0∞) (ε : ℝ) : ℝ :=
  sInf {t : ℝ | 0 < t ∧ ENNReal.ofReal ε ≤ P {ω | Z ω ≤ ENNReal.ofReal t}}

def Prototype.quantile (p : Prototype Ω) (ε : ℝ) (j : ℕ) : ℝ :=
  lowerQuantile p.law (p.measurement j) ε

def infinitelyOften (A : ℕ → Set Ω) : Set Ω := ⋂ n, ⋃ j ≥ n, A j

def smallMeasurements (p : Prototype Ω) (ε : ℝ) : Set Ω :=
  infinitelyOften (fun j => {ω | p.measurement j ω ≤ ENNReal.ofReal (2 * p.quantile ε j)})

/-- Eventual deterministic lower bound; it allows an infinite extended liminf. -/
def PositiveLowerScale (b : ℕ → ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ j in atTop, c ≤ b j

def RecordLow (b : ℕ → ℝ) (j : ℕ) : Prop := ∀ i ≤ j, b j ≤ b i

/-- Total records, with value zero when no qualifying index exists. -/
def nextRecord (b : ℕ → ℝ) (n : ℕ) (t : ℝ) : ℕ :=
  if h : ∃ j, n ≤ j ∧ RecordLow b j ∧ b j < t then Nat.find h else 0

@[simp] theorem firstCandidate_false : firstCandidate (fun _ => False) = none := by
  simp [firstCandidate]
@[simp] theorem prototypeMeasurement_failure (cost : ℕ → ℝ≥0∞) :
    prototypeMeasurement (fun _ => False) cost = 1 := by
  simp [prototypeMeasurement]
theorem firstCandidate_spec {valid : ℕ → Prop} {k : ℕ}
    (h : firstCandidate valid = some k) : valid k := by
  unfold firstCandidate at h
  split at h
  next hex =>
    have hk : Nat.find hex = k := Option.some.inj h
    exact hk ▸ Nat.find_spec hex
  next => cases h
@[simp] theorem weightedPrototype_zero (μ : Measure Ω) :
    weightedPrototype μ (fun _ => 0) = 0 := by simp [weightedPrototype]
theorem nextRecord_spec {b : ℕ → ℝ} {n : ℕ} {t : ℝ}
    (h : ∃ j, n ≤ j ∧ RecordLow b j ∧ b j < t) :
    n ≤ nextRecord b n t ∧ RecordLow b (nextRecord b n t) ∧ b (nextRecord b n t) < t := by
  simp only [nextRecord, dif_pos h]
  exact Nat.find_spec h
end CriticalFK.S15
