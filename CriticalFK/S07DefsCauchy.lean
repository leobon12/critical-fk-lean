import CriticalFK.F04PathDefinitions
import CriticalFK.F04GeneratorDefinitions
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-! §5.1, pp.52–66. The raw and killed paths are exactly F04's corrected
càdlàg objects. All selections below are total; existence, uniqueness and
measurability are separate obligations, never fields of assumed structures. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.S07

abbrev RawPath := F04.CadlagPath
abbrev CornerPath := F04.LifetimePath
abbrev IsRawCauchyLaw := F04.IsCauchyPairLaw
abbrev IsCornerTransform := F04.IsCornerTransform

/-- The fallback has mass zero. The existence proposition removes it. -/
def rawCauchyLaw : Measure RawPath :=
  if h : ∃ P : Measure RawPath, IsRawCauchyLaw P then h.choose else 0

/-- Full killed-path law, including lifetime; never a normalized survival law. -/
def cornerLaw (z : ℝ × ℝ) : Measure CornerPath :=
  if h : ∃ Q : Measure CornerPath, IsCornerTransform rawCauchyLaw z Q
  then h.choose else 0

inductive Side | left | right deriving DecidableEq
instance : MeasurableSpace Side := ⊤
instance : MeasurableSingletonClass Side := ⟨fun _ => trivial⟩

def coordinate (a : Side) (z : ℝ × ℝ) : ℝ :=
  match a with | .left => z.1 | .right => z.2

def sidePath (v : CornerPath) (a : Side) (t : ℝ≥0) : ℝ :=
  coordinate a (v.2.val t)

def sideLeft (v : CornerPath) (a : Side) (t : ℝ≥0) : ℝ :=
  Function.leftLim (sidePath v a) t

def sideJump (v : CornerPath) (a : Side) (t : ℝ≥0) : ℝ :=
  sidePath v a t - sideLeft v a t

def perimeter (v : CornerPath) (t : ℝ≥0) : ℝ :=
  (v.2.val t).1 + (v.2.val t).2

def IsJump (v : CornerPath) (j : ℝ≥0 × Side) : Prop :=
  0 < j.1 ∧ (j.1 : ℝ≥0∞) < v.1 ∧ sideJump v j.2 j.1 ≠ 0

/-- Strong path properties needed for the completed occurrence construction.
They are conclusions in L5.1, not assumptions on a stochastic input law. -/
def CornerRegular (v : CornerPath) : Prop :=
  0 < v.1 ∧ v.1 < ⊤ ∧ F04.ApproachesCorner v ∧
  (∀ t : ℝ≥0, (t : ℝ≥0∞) < v.1 → v.2.val t ∈ F04.positiveQuadrant) ∧
  (∀ a (t : ℝ≥0), 0 < t → (t : ℝ≥0∞) < v.1 → 0 < sideLeft v a t) ∧
  (∀ t : ℝ≥0, v.1 ≤ (t : ℝ≥0∞) → v.2.val t = 0) ∧
  (∀ t, sideJump v .left t = 0 ∨ sideJump v .right t = 0)

/-- Optional slots let finite and empty jump lists use the same product space. -/
instance jumpSlotMeasurable : MeasurableSpace (Option (ℝ≥0 × Side)) :=
  MeasurableSpace.comap (fun o : Option (ℝ≥0 × Side) =>
    ((if o.isSome then 1 else 0 : ℕ), o.getD (0, .left))) inferInstance

abbrev JumpEnumeration := CornerPath → ℕ → Option (ℝ≥0 × Side)

def IsJumpEnumeration (e : JumpEnumeration) : Prop :=
  Measurable e ∧ ∀ v,
    (∀ j, IsJump v j ↔ ∃ n, e v n = some j) ∧
    (∀ n m j, e v n = some j → e v m = some j → n = m)

def jumpEnumeration : JumpEnumeration :=
  if h : ∃ e, IsJumpEnumeration e then h.choose else fun _ _ => none

def jumpSize (v : CornerPath) (n : ℕ) : ℝ :=
  match jumpEnumeration v n with
  | none => 0
  | some j => |sideJump v j.2 j.1|

def positiveJump (v : CornerPath) (n : ℕ) : Prop :=
  ∃ j, jumpEnumeration v n = some j ∧ 0 < sideJump v j.2 j.1

def negativeJump (v : CornerPath) (n : ℕ) : Prop :=
  ∃ j, jumpEnumeration v n = some j ∧ sideJump v j.2 j.1 < 0

/-- Extended sums retain infinity instead of defaulting a divergent real tsum. -/
def offspringPower (positive : Bool) (p : ℝ) (v : CornerPath) : ℝ≥0∞ :=
  ∑' n, if (if positive then positiveJump v n else negativeJump v n)
    then ENNReal.ofReal (Real.rpow (jumpSize v n) p) else 0

def integratedPower (p : ℝ) (v : CornerPath) : ℝ≥0∞ :=
  ∫⁻ t : ℝ in {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal t < v.1},
    ENNReal.ofReal (Real.rpow (perimeter v (Real.toNNReal t)) (p - 1))

/-- Fresh uniform relative target, with Lebesgue mass one on (0,1). -/
def uniformSplitLaw (s : ℝ) : Measure CornerPath :=
  Measure.bind (volume.restrict (Ioo (0 : ℝ) 1))
    (fun u => cornerLaw (s * u, s * (1 - u)))

def negativeMean (p : ℝ) : ℝ≥0∞ :=
  ∫⁻ v, offspringPower false p v ∂uniformSplitLaw 1

def positiveMean (p : ℝ) : ℝ≥0∞ :=
  ∫⁻ v, offspringPower true p v ∂uniformSplitLaw 1

/-- This beta integral has no normalization hidden in its name. -/
def betaCost (p : ℝ) : ℝ :=
  ∫ u in Ioi (0 : ℝ), Real.rpow u (p - 2) / (1 + u) ^ 2

example : coordinate .left (3, 4) = 3 := rfl
example (z : ℝ × ℝ) (h : ¬ ∃ Q : Measure CornerPath,
    IsCornerTransform rawCauchyLaw z Q) : cornerLaw z = 0 := by
  simp [cornerLaw, h]
example : F04.cornerH (0, 1) = 0 := by simp [F04.cornerH, F04.positiveQuadrant]

end CriticalFK.S07
