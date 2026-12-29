import IGBlueprint.Lib.N6_5InitialCouple
import IGBlueprint.Lib.N9_2

/-!
# Uniform estimates for level lines at κ = 4

The interior exponent is some fixed positive number, rather than the sharp 1/2.
`PrefixStop.Valid` encodes a stopping rule for the curve's own past. Restriction
to `S.live` discards stops at the terminal endpoint and rules which never stop.
Conditional probabilities are probabilities under the conditional future law. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set IGBlueprint
open scoped ENNReal

namespace CriticalFK.S47

/-- The four weight pairs needed for the critical gluing argument. -/
def Weight (a : ℝ) : Prop := a = -1 ∨ a = 0

/-- Coordinates relative to the starting point `W`; equalities of force points
with the start are allowed, on their specified sides. -/
def forceWord (l r VL W VR : ℝ) : Word :=
  ⟨[(VL - W, l)], [(VR - W, r)]⟩

/-- The future enters the Euclidean open ball. -/
def meetsBall (z : ℂ) (r : ℝ) : Set Curve :=
  {d | (d.finiteTrace ∩ Metric.ball z r).Nonempty}

/-- Distance to the stopped trace together with the real line. -/
def clearance (past : Curve) (z : ℂ) : ℝ :=
  Metric.infDist z (past.finiteTrace ∪ Set.range Complex.ofReal)

/-- A uniform power bound in the physical remaining domain, simultaneously at
all its interior points and all relative scales, under the conditional law. -/
def Interior : Prop :=
  ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
    ∀ l r : ℝ, Weight l → Weight r →
    ∀ S : PrefixStop, S.Valid →
    Conditional ((chordal 4 (Word.adjacent l r)).restrict S.live) S.cut S.tail
      (fun past ν => ∃ U f,
        IsComp (half \ past.trace) U ∧ ChordChart f U past.finish pole ∧
        ∀ z : ℂ, pt z ∈ U → ∀ s ∈ Ioo (0 : ℝ) 1,
          ν (meetsBall z (s * clearance past z)) ≤ ENNReal.ofReal (C * s ^ c))

/-- Uniformity includes force points arbitrarily close to the tested boundary
point or the start. Translation by `-W` is built into both the law and the ball. -/
def Boundary : Prop :=
  ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
    ∀ l r : ℝ, Weight l → Weight r →
    ∀ VL W VR : ℝ, VL ≤ W → W ≤ VR →
    ∀ x : ℝ, x ≠ W → ∀ s ∈ Ioo (0 : ℝ) 1,
      chordal 4 (forceWord l r VL W VR)
        (meetsBall ((x - W : ℝ) : ℂ) (s * |x - W|)) ≤
          ENNReal.ofReal (C * s ^ c)

/-- The conditional future is the image of a half-plane chord, and that chord
obeys the same boundary estimate at every boundary location and scale.
`HasLawOn` includes a.e. measurability of the map of curves. -/
def BoundaryPast : Prop :=
  ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
    ∀ l r : ℝ, Weight l → Weight r →
    ∀ S : PrefixStop, S.Valid →
    Conditional ((chordal 4 (Word.adjacent l r)).restrict S.live) S.cut S.tail
      (fun past ν => ∃ U f w,
        IsComp (half \ past.trace) U ∧ ChordChart f U past.finish pole ∧
        w.legal ∧ HasLawOn (chordal 4 w) (fun d => d.map f) ν ∧
        ∀ x : ℝ, x ≠ 0 → ∀ s ∈ Ioo (0 : ℝ) 1,
          chordal 4 w (meetsBall (x : ℂ) (s * |x|)) ≤
            ENNReal.ofReal (C * s ^ c))

end CriticalFK.S47
