import CriticalFK.P967Query

/-! P1661: the corrected text of `P967.RoutesTight`. Nothing here or in the files of its proof (`P1661Dip`,
`P1661Limit`, `P1661`) uses the old text, so they compile before and after the correction of `P967Query`. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1661
open I01
open P967 (routePath)

/-- The walk alone, from splits whose sides are both at least the fraction 1/L of the perimeter. -/
def RoutesTight : Prop :=
  ∀ P : ℕ → ℝ, (∀ j, 0 < P j) → Tendsto P atTop atTop → ∀ (K : ℝ) (L : ℕ) (η : ℝ≥0∞), 0 < η →
    ∃ S : Set S12.SidePath, IsCompact S ∧ ∀ᶠ j in atTop,
      ∀ b : S08.SideLengths, (b.perimeter:ℝ) ≤ K * P j → (∀ s, b.perimeter ≤ L * (b.get s + 1)) →
        S08.peelingSequenceLaw b {s | routePath (P j) (b,S48.stopWord s) ∉ S} ≤ η

end CriticalFK.P1661
