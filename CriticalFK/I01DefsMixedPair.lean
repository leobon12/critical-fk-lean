import CriticalFK.I01DefsSurface
import CriticalFK.I01DefsActualSurface

/-! The exact law of sphere, central loop and height for maps of all sizes. `IsRawSurfaceExtraction` fixes this law only up to null sets; the exact chances of the central loop
(`P1758.CentralChance`, `P1758.FairColour`) need the law itself. `MixedPair` is the fourth clause of `I01.IsSharedInput`. The definitions stood in
`P701Fields`, `P701FieldsLaw`, `P1758Split`, `P1758Gaps`, `P1816Defs` and `I01DefsSharedInput`; names and texts are the old ones. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical BigOperators

namespace CriticalFK.P701

abbrev Target := ST2.State × ST3.LoopCollection

def sphereLoops : Measure Target :=
  (ST2.Pcrit : Measure ST2.State).prod (ST3.cle4Law : Measure ST3.LoopCollection)

end CriticalFK.P701

namespace CriticalFK.I01

/-! What the input shows in the chart g. -/

/-- State and loops with the marks at 0, 1, ∞, the central loop in this chart, the height, and the colour: whether the first
mark lies on the blue side of the central loop. -/
abbrev MarkedTarget := (ST2.State × ST3.LoopCollection) × (ST3.Loop × Bool) × ℝ

def markedTarget (s : S09.SphereMarked) (h : ℝ) : MarkedTarget :=
  (gaugeTarget .marks s.1,(gaugeLoop .marks s,decide (markBlue s)),h)

end CriticalFK.I01

namespace CriticalFK.P1758
open CriticalFK.I01 CriticalFK.P701
open ST3 (Loop LoopCollection Occurrence occurrenceLoop)

/-- Constants of the weight of a loop with length s: s^a exp(-bs-c/s). -/
structure Shape where
  a : ℝ
  b : ℝ
  c : ℝ
  b_nonneg : 0 ≤ b
  c_nonneg : 0 ≤ c

/-- Weight of a loop with length s among the candidates for the central loop. -/
def Shape.weight (g : Shape) (s : ℝ) : ℝ := s ^ g.a * Real.exp (-(g.b * s) - g.c / s)

/-- State with loops, and height. -/
abbrev Place := Target × ℝ

/-- A Borel version of the length of the loops of the critical sphere. -/
structure IsLength (ℓ : ST2.State × Loop → ℝ) : Prop where
  borel : Measurable ℓ
  eq : ∀ᵐ T ∂sphereLoops, ∀ i : Occurrence T.2, ℓ (T.1,occurrenceLoop i) = S09.intrinsicLength T.1 (occurrenceLoop i)

/-- Weight of a loop l of the sphere T with height h: its length in the unit P is e^h ℓ. -/
def loopWeight (g : Shape) (ℓ : ST2.State × Loop → ℝ) (X : Place) (l : Loop) : ℝ≥0∞ :=
  ENNReal.ofReal (g.weight (Real.exp X.2 * ℓ (X.1.1,l)))

end CriticalFK.P1758

namespace CriticalFK.P1816
open CriticalFK.I01 CriticalFK.P701 CriticalFK.P1758

/-- The weight of a loop is s^5 exp(-s-1/s), s its length in the unit P. -/
def shape : Shape := ⟨5,1,1,zero_le_one,zero_le_one⟩

/-- The exact law of what the input shows in the chart `marks`: state and loops of the critical sphere, a loop l counted with weight
s^5 exp(-s-1/s), s = e^h len l, height with density exp(-4h) dh, and a fair colour. -/
def MixedPair (Λ : Measure SurfaceInput) : Prop :=
  ∃ ℓ, IsLength ℓ ∧ ∃ c : ℝ≥0∞, ∀ B : Set MarkedTarget, MeasurableSet B →
    Λ {v | markedTarget v.2.1.1 v.2.1.2 ∈ B} = c * ∫⁻ X : Place, ENNReal.ofReal (Real.exp (-4 * X.2)) *
      ∫⁻ l, loopWeight shape ℓ X l * ∫⁻ b, B.indicator 1 (X.1,(l,b),X.2) ∂S08.fairSide ∂S08.loopCounting X.1.2
        ∂sphereLoops.prod volume

end CriticalFK.P1816
