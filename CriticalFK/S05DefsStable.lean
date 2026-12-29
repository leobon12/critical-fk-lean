import CriticalFK.S05Defs

/-! The signed stable pair in the paper's fixed time units. Both large and
small jumps are centered, so these are the zero-mean strictly stable laws.
The r=1 and r=3/2 endpoints are not claimed to satisfy the subcritical results. -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.S05

def signedDensity (γ u : ℝ) : ℝ≥0∞ :=
  if u = 0 then 0 else ENNReal.ofReal
    (jumpCoefficient γ (decide (0 < u)) * |u| ^ (-1 - index γ))

def signedLevyMeasure (γ : ℝ) : Measure ℝ := volume.withDensity (signedDensity γ)

def sizeIntensity (γ : ℝ) (positive : Bool) : Measure ℝ :=
  (volume.restrict (Ioi (0 : ℝ))).withDensity fun l =>
    ENNReal.ofReal (jumpCoefficient γ positive * l ^ (-1 - index γ))

instance (γ : ℝ) : SFinite (signedLevyMeasure γ) := by
  unfold signedLevyMeasure
  infer_instance

abbrev RawJumps := ℕ → Option (ℝ × ℝ)

def stableJumpsLaw (γ : ℝ) : Measure RawJumps :=
  MoT.poissonSeq ((volume.restrict (Ioi (0 : ℝ))).prod (signedLevyMeasure γ))

def compensatedSum (γ : ℝ) (j : RawJumps) (ε : ℝ) (t : ℝ≥0) : ℝ :=
  (∑' n, (j n).elim 0 fun a => if a.1 ≤ t ∧ ε < |a.2| then a.2 else 0) -
    (t : ℝ) * ((jumpCoefficient γ true - jumpCoefficient γ false) /
      (index γ - 1) * ε ^ (1 - index γ))

def stableCoordinate (γ : ℝ) (j : RawJumps) (t : ℝ≥0) : ℝ :=
  limUnder atTop fun n : ℕ => compensatedSum γ j ((1 / 2 : ℝ) ^ n) t

def stablePair (γ : ℝ) (j : RawJumps × RawJumps) : LengthPath :=
  let f := fun t => (stableCoordinate γ j.1 t, stableCoordinate γ j.2 t)
  if h : IsCadlag f then ⟨f, h⟩ else constantLengths 0

def stableLaw (γ : ℝ) : Measure LengthPath :=
  ((stableJumpsLaw γ).prod (stableJumpsLaw γ)).map (stablePair γ)

def positiveThrough (z : Split) (t : ℝ≥0) (w : LengthPath) : Prop :=
  ∀ s ∈ Icc 0 t, z + w.val s ∈ positiveSplits

def hWeight (γ : ℝ) (z : Split) (t : ℝ≥0) (w : LengthPath) : ℝ≥0∞ :=
  if positiveThrough z t w then
    ENNReal.ofReal ((total z / total (z + w.val t)) ^ (1 + index γ)) else 0

/-- This is a subprobability measure. No normalization conditional on survival. -/
def survivingStableLaw (γ : ℝ) (z : Split) (t : ℝ≥0) :
    Measure (ℝ≥0 → Split) :=
  ((stableLaw γ).withDensity (hWeight γ z t)).map
    (fun w s => z + w.val (min s t))

/-- Intrinsic, finite-dimensional characteristic-function specification of
the Lévy triplet, with truncation u 1{|u|≤1}; Gaussian coefficient is zero. -/
def levyExponent (γ θ : ℝ) : ℂ :=
  Complex.I * (θ * truncationDrift γ) +
    ∫ u, Complex.exp (Complex.I * (θ * u)) - 1 -
      (if |u| ≤ 1 then Complex.I * (θ * u) else 0) ∂signedLevyMeasure γ

def StableSpecification (γ : ℝ) : Prop :=
  IsProbabilityMeasure (stableLaw γ) ∧
  MoT.Lev.IsStable (index γ) (fun t w => (w.val t).1) (stableLaw γ) ∧
  MoT.Lev.IsStable (index γ) (fun t w => (w.val t).2) (stableLaw γ) ∧
  IndepFun (fun w t => (w.val t).1) (fun w t => (w.val t).2) (stableLaw γ) ∧
  ∀ i : Bool, ∀ t : ℝ≥0,
    Integrable (fun w => sideValue (w.val t) i) (stableLaw γ) ∧
    (∫ w, sideValue (w.val t) i ∂stableLaw γ) = 0 ∧
    ∀ θ : ℝ, (∫ w, Complex.exp (Complex.I * (θ * sideValue (w.val t) i))
      ∂stableLaw γ) = Complex.exp ((t : ℝ) * levyExponent γ θ)

/-- Infinite marked Poisson intensity, separately for each side and sign. -/
def markedIntensity {D : Type} [MeasurableSpace D]
    (γ : ℝ) (K : ℝ → Measure D) (positive : Bool) : Measure (ℝ × ℝ × D) :=
  (volume.restrict (Ioi (0 : ℝ))).prod
    ((sizeIntensity γ positive).bind fun l => (K l).map (fun d => (l, d)))

/-- Initial two-mark intensity, with the same positive constant retained
before and after cutting. -/
def splitIntensity (γ C : ℝ) : Measure Split :=
  (volume.restrict positiveSplits).withDensity fun z =>
    ENNReal.ofReal (C * total z ^ (-1 - index γ))

example (γ : ℝ) : signedDensity γ 0 = 0 := by simp [signedDensity]
example (γ : ℝ) : truncationDrift γ =
    -(jumpCoefficient γ true - jumpCoefficient γ false) / (index γ - 1) := by
  simp only [truncationDrift, jumpCoefficient, Bool.false_eq_true, if_false, if_true]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring
example (γ : ℝ) (ε : ℝ) : compensatedSum γ (fun _ => none) ε 0 = 0 := by
  simp [compensatedSum]

end CriticalFK.S05
