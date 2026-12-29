import CriticalFK.P1247Defs
import CriticalFK.S43Statements

/-! P1247: the reversal of one label in ONE Dirichlet domain, in characters. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1247
open S10

/-- The first layer with heights `c ± 2λ`, as a function of the field. -/
def lay (U : Window) (c : ℝ) : Fld U → Layer := twoValued U c (2 * heightGap) (2 * heightGap)

/-- Subtracting `4λ` in the cell `i` turns the label `c + 2λ` into `c - 2λ`, jointly with every event
`B` which looks only at the closed set. The field is tested by all characters. -/
def LabelFlip (U : Window) (c : ℝ) : Prop :=
  ∀ (i : ℕ) (B : Set Layer), MeasurableSet B →
    (∀ A A' : Layer, A.trace = A'.trace → (A ∈ B ↔ A' ∈ B)) → ∀ φ : Test U,
    (∫ h in {h | lay U c h ∈ B ∧ CellIndex U (lay U c h) i ∧
        (lay U c h).label i = c + 2 * heightGap},
      cis (h φ - 4 * heightGap * ∫ z in points (cell U (lay U c h) i), φ z)
        ∂gffLaw U (fun _ => c)) =
    ∫ h in {h | lay U c h ∈ B ∧ CellIndex U (lay U c h) i ∧
        (lay U c h).label i = c - 2 * heightGap}, cis (h φ) ∂gffLaw U (fun _ => c)

end CriticalFK.P1247
