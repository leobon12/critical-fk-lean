import CriticalFK.S10StatementsCapture

/-! P212: closed propositions with a source in the literature. -/
noncomputable section
open MeasureTheory Set IGBlueprint
open scoped Classical
namespace CriticalFK.P212
open S10

/-- Almost surely the closure of every cell of the set with values `c ± 2λ` in a Jordan domain stays
in the open domain. Source: Aru, Sepulveda, Werner, arXiv 1603.03362, quoted as Proposition 3.5 (ii)
in Aru, Sepulveda, arXiv 1801.03828, p. 11. PROVED here: `P212.rimAvoidance_of` (P212Final.lean). -/
def RimAvoidance : Prop := ∀ U : Window, IsJordanWindow U → ∀ c : ℝ,
  ∀ᵐ h ∂gffLaw U (fun _ => c * heightGap), ∀ n, CellIndex U (fullLayer U c h) n →
    closure (points (cell U (fullLayer U c h) n)) ⊆ points U

/-- A consequence of the first clause of `S10.P5_7_line` (`P212.levelLineTrunk_of`): `S10.TrunkIdentity` almost surely, for marks with any law which are independent of the field (fixed
marks are the Dirac laws; both sides are measurable functions of the marks and the field, so the
two forms are equivalent). Source: Miller, Sheffield, Werner, CLE percolations, arXiv 1602.03884,
Proposition 5.3 (ii), p. 29, second and third property, and its proof, pp. 29-31. -/
def LevelLineTrunk : Prop := ∀ c : ℝ, ∀ ν : Measure (ℂ × ℂ), IsProbabilityMeasure ν →
  (∀ᵐ e ∂ν, e.1 ∈ S04.boundaryCircle ∧ e.2 ∈ S04.boundaryCircle ∧ e.1 ≠ e.2) →
    ∀ᵐ w ∂ν.prod (gffLaw dWin (fun _ => c * heightGap)), TrunkIdentity c w.1.1 w.1.2 w.2

end CriticalFK.P212
