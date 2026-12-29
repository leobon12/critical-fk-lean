import CriticalFK.S04DefsLimits
import MoT.S33P1M
import MoT.ForBase

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc
open scoped ENNReal Classical

namespace CriticalFK.S04

/-- A boundary point is an occurrence on the circle, not a landing point of
a possibly non-Jordan physical embedding. -/
def boundaryCircle : Set ℂ := {z | ‖z‖ = 1}

def turn (x z : ℂ) : ℝ :=
  if 0 ≤ (z / x).arg then (z / x).arg / (2 * Real.pi)
  else (z / x).arg / (2 * Real.pi) + 1

def circleFrom (x : ℂ) (t : ℝ) : ℂ := x * Complex.exp ((2 * Real.pi * t : ℝ) * Complex.I)

def initialArc (x : ℂ) (t : ℝ) : Set ℂ := {z | z ∈ boundaryCircle ∧ turn x z < t}

def arcMeasure (ν : Measure ℂ) (x y : ℂ) : Measure ℂ :=
  ν.restrict (initialArc x (turn x y))

/-- Generalized inverse, including the specified zero fallback of real sInf.
On positive diffuse full-support circle measures it is the length homeomorphism. -/
def boundaryLabel (ν : Measure ℂ) (x : ℂ) (t : ℝ) : ℂ :=
  circleFrom x (sInf {u : ℝ | u ∈ Icc 0 1 ∧
    ENNReal.ofReal (Int.fract t) * ν univ ≤ ν (initialArc x u)})

def lengthProbability (ν : Measure ℂ) : Measure ℂ := (ν univ)⁻¹ • ν

def CircleLength (ν : Measure ℂ) (s : ℝ) : Prop :=
  ν boundaryCircleᶜ = 0 ∧ ν univ = ENNReal.ofReal s ∧
  (∀ z, ν {z} = 0) ∧
  ∀ O : Set ℂ, IsOpen O → (O ∩ boundaryCircle).Nonempty → 0 < ν O

abbrev RootedState := DiskState × ℂ

def sampledRootLaw (γ s : ℝ) : Measure RootedState :=
  (diskLaw γ s).bind fun d => (lengthProbability d.2.2).map (fun x => (d, x))

/-- Relative LENGTH of the arc from `x` (included) to `y` (excluded), a number in [0,1].
`turn x y` is only the Euclidean angle of `y` seen from `x`, divided by 2π. -/
def lengthTurn (ν : Measure ℂ) (x y : ℂ) : ℝ :=
  (ν (initialArc x (turn x y)) / ν univ).toReal

/-- Root and second length sample, recorded through the relative LENGTH of the
first arc, p.34 (corrected: not the angle). -/
def splitLaw (γ s : ℝ) : Measure (RootedState × ℝ) :=
  (sampledRootLaw γ s).bind fun p =>
    (lengthProbability p.1.2.2).map fun y => (p, lengthTurn p.1.2.2 p.2 y)

def prescribedTargetLaw (γ s t : ℝ) : Measure (RootedState × ℂ) :=
  (sampledRootLaw γ s).map fun p => (p, boundaryLabel p.1.2.2 p.2 t)

/-- An additional independent length sample, retaining the prescribed label. -/
def auxiliaryMarkLaw (γ s t : ℝ) : Measure ((RootedState × ℂ) × ℂ) :=
  (prescribedTargetLaw γ s t).bind fun p =>
    (lengthProbability p.1.1.2.2).map fun z => (p, z)

def halfLength (γ : ℝ) (h : HField) : Measure ℝ :=
  ENNReal.ofReal (boundaryScale γ) • boundaryInitial γ {0}ᶜ h

def diskHalfLaw (γ s : ℝ) : Measure HField :=
  (shapeLaw γ).map fun ω => chg γ hWin Complex.log (diskField γ s ω)

/-- Conditional iid marking, tested on invariant observations of the
unmarked surface; no standard-Borel quotient of all surfaces is assumed. -/
def MarkingIdentity (γ s : ℝ) : Prop :=
  ∀ F G : Bead γ → ℝ≥0∞, Measurable F → Measurable G → (∀ b, G b ≠ ⊤) →
    (∀ (h : HField) (a b : ℝ),
      G (Bead.of γ (chg γ hWin (S33P1.markChart a b) h)) = G (Bead.of γ h)) →
    ∫⁻ h, G (Bead.of γ h) * F (Bead.of γ h) ∂diskHalfLaw γ s =
      ∫⁻ h, G (Bead.of γ h) * ((ENNReal.ofReal s)⁻¹ ^ 2 *
        ∫⁻ b, ∫⁻ a, F (Bead.of γ (chg γ hWin (S33P1.markChart a b) h))
          ∂halfLength γ h ∂halfLength γ h) ∂diskHalfLaw γ s

/-- Countably many relative labels. The topology is the product topology. -/
def labelState (t : ℕ → ℝ) (d : DiskState) : DiskState × (ℕ → ℂ) :=
  (d, fun j => boundaryLabel d.2.2 (-1) (t j))

def labelledDiskLaw (γ s : ℝ) (t : ℕ → ℝ) : Measure (DiskState × (ℕ → ℂ)) :=
  (diskLaw γ s).map (labelState t)

example (x : ℂ) : circleFrom x 0 = x := by simp [circleFrom]
example (ν : Measure ℂ) (x y : ℂ) (B : Set ℂ) (hB : MeasurableSet B) :
    arcMeasure ν x y B = ν (B ∩ initialArc x (turn x y)) := by
  exact Measure.restrict_apply hB
example : lengthProbability (0 : Measure ℂ) = 0 := by simp [lengthProbability]
example (γ s : ℝ) : criticalDisk s = diskLaw 2 s := rfl

end CriticalFK.S04
