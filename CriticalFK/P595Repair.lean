import CriticalFK.P596Charts
import CriticalFK.P1625Defs

/-! (1) The local type of a block sees the colour of its pieces (`I01.blockKinds`, `I01.addressBlue`): passage costs count primal walks only, and the raw
block does not say which side of its loops is primal. (2) A block protects K only if every piece of the chart which comes near K belongs to the
block (`I01.PiecesNear`, second clause of `I01.BlockProtects`). With the stars of its pieces alone, a ring which separates two pieces of the block
may belong to no block. The notions stand in `I01DefsActualSurface.lean`; `P595.MovingReadout` of this file is now `P701.MovingReadout` = `P701.Gap9`. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P595
open I01

theorem L7_20_readout_of (h : P701.MovingReadout) : L7_20_readout_actual := h.imp fun _ h => h.1

/-- The moved clause contains the old one. -/
theorem profile_of_moved {Φ : UnitReading} (hm : ∀ u c b, Measurable (Φ u c b)) (hl : LocalUnitReading Φ)
    (h : P1625.IsMovedReading Φ) : IsProfileReading Φ :=
  ⟨hm,hl,fun g hg K hK => (h g hg K hK).imp fun _ h => h.1⟩

end CriticalFK.P595
