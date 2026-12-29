import CriticalFK.S10DefsCLE
import CriticalFK.S43Statements

/-! Named obligations, not assumed theorems. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal
namespace CriticalFK.S10

/-- D6.1a, p. 86. The auxiliary field is one scalar whole-plane GFF with
an independent uniform phase; all real lifts differ by one common period.
Repair: a standard Borel realization is asserted, not presumed from an
uncountable algebraic dual. from: library N21_2, N22_1PlaneModel. -/
def D6_1a : Prop :=
  heightGap = Real.pi / 2 ∧ commonPeriod = 4 * heightGap ∧
  IsWPField auxiliaryLaw ∧
  (∀ (P : Measure PlaneField), IsProbabilityMeasure P →
    LQGMetric.IsWholePlaneGFF id P → phaseMixture P = auxiliaryLaw) ∧
  (∀ (U : Window) (h k : Fld U),
    reduceField commonPeriod h = reduceField commonPeriod k ↔
      ∃ j : ℤ, k = shift h ((j : ℝ) * commonPeriod)) ∧
  (∀ (U V : Window) (f : ℂ → ℂ),
    IsUniformization (atInfinity f) (onSphere V) (onSphere U) →
      Measurable (scalarPullback U V f) ∧
      ∀ h : Fld U, PullAdd f (fun _ => 0) h (pullAdd V f (fun _ => 0) h)) ∧
  (∃ (encode : AuxiliaryField → ℕ → ℝ) (decode : (ℕ → ℝ) → AuxiliaryField),
    Measurable encode ∧ Measurable decode ∧
    ∀ᵐ J ∂auxiliaryLaw, decode (encode J) = J) ∧
  (∀ U : Window, Measurable (localField U) ∧
    IsExteriorKernel U (exteriorKernel U)) ∧
  (∀ c s, sideHeight c s = c + s.sign * heightGap) ∧
  Real.sqrt (2 * Real.pi) * Real.sqrt (Real.pi / 8) = heightGap

/-- U6.1a, p. 86. Constant-data Dirichlet fields have their unique full
two-valued thin local sets, including the endpoint a+b=2λ; ±2λ gives signed
CLE4 with independent fair signs. Uniqueness tests the entire conditional
Gaussian prescription, not merely the values of a harmonic function.
The loops are read as hole boundaries for bounded windows only: in an exterior window
the hole around the coordinate pole is punctured, and its frontier on the sphere is a
loop and the pole. The fair signs hold for all windows.
from: D6.1a; X-ASW-BTLS, X-WW-Level, X-MSW-CPI. -/
def U6_1a : Prop := S43.U6_1a

def U6_1a_signs : Prop := S43.U6_1a_signs

end CriticalFK.S10
