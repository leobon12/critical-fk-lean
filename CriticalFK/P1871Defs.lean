import CriticalFK.P567Plan
import CriticalFK.P1758Laws
import CriticalFK.P705Defs

/-! P1871: the repaired text of `P567.PalmFormula`. An ordinary extraction fixes its limit sphere only up
to a Möbius chart, and the colour of its first mark is a fair coin. So the density stands in the chart of the marks
(`I01.markedTarget`: state, loops, central loop, colour, height with the marks at 0, 1, ∞). -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1871
open I01 P701 P1758
open ST3 (Loop)

/-- The density of `P567.PalmFormula` at a loop l of the sphere X.1 with height X.2; ℓ is a Borel version of the length. -/
def dens (ℓ : ST2.State × Loop → ℝ) (b p c κ : ℝ) (q : Place × Loop) : ℝ≥0∞ :=
  let u := κ * ℓ (q.1.1.1,q.2) * Real.exp q.1.2
  ENNReal.ofReal (c * Real.exp (b * q.1.2) * u ^ p * Real.exp (-u - u⁻¹))

def arrange (q : (Place × Loop) × Bool) : MarkedTarget := (q.1.1.1,(q.1.2,q.2),q.1.1.2)

/-- Critical sphere with its loops, Lebesgue height, every loop which splits 0 from ∞ with the density, and a fair colour. -/
def palmMeasure (ℓ : ST2.State × Loop → ℝ) (b p c κ : ℝ) : Measure MarkedTarget :=
  ((((sphereLoops.prod (volume : Measure ℝ) ⊗ₘ loopsOf).withDensity (dens ℓ b p c κ)).restrict {q | P705.Splits q.2}).prod
    S08.fairSide).map arrange

/-- **Repaired text of `P567.PalmFormula`.** It holds for every Borel version ℓ of the length, and there is one. -/
def PalmFormula {Ω : Type} [MeasurableSpace Ω] (x : OrdinaryData Ω) : Prop :=
  ∃ b p c κ : ℝ, 0 < c ∧ 0 < κ ∧ (∃ ℓ, IsLength ℓ) ∧ ∀ ℓ, IsLength ℓ →
    x.law.map (fun ω => markedTarget (x.limit ω) (x.height ω)) = palmMeasure ℓ b p c κ

/-- Repaired text of `P567.Gap2`. -/
def Gap2 : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (x : OrdinaryData Ω), IsOrdinaryExtraction x → PalmFormula x

end CriticalFK.P1871
