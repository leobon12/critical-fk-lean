import CriticalFK.P25Statement

/-! P201: the two statements of P25 which `S43.U6_1a` uses, as closed propositions. Both are proved
(`P201Given`), so `P201.U6_1a_new` has no hypothesis. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint CriticalFK.S10

namespace CriticalFK.P201

/-- Existence of the two-valued sets, for all arguments. -/
def ExistsTwoValued : Prop := ∀ (U : Window), P25.BoundedDisk U → ∀ c a b : ℝ,
  0 < a → 0 < b → 2 * heightGap ≤ a + b → ∃ F : Fld U → Layer, TwoValuedMap U c a b F

/-- The cells of the two-valued set for `±2λ` are Jordan domains, for all arguments. -/
def JordanCells : Prop := ∀ (U : Window), P25.BoundedDisk U → ∀ (c : ℝ) (F : Fld U → Layer),
  TwoValuedMap U c (2 * heightGap) (2 * heightGap) F →
    ∀ᵐ h ∂gffLaw U (fun _ => c), ∀ n, CellIndex U (F h) n → JordanDisk (onSphere (cell U (F h) n))

end CriticalFK.P201
