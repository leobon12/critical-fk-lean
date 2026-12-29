import CriticalFK.P1926
import CriticalFK.P1755

/-! P1926: `P1402.Gap5` for the repaired good event, from the finished text and `H22.OpenRare`. Apart from the main file, so
that `P1755` can import that one after the repair of `P1300.Balanced`. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal Classical
namespace CriticalFK.P1926
open I01

/-- `P1402.Gap5` for the repaired good event (`H22.Balanced`). -/
theorem mostly (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) : P1402.OnScales fun c bound P =>
    Tendsto (fun j => ((pairLaw (P j)).prod mosaicMarkLaw)
      {z | z ∈ P1402.chartEvent c bound (P j) ∧ ¬ H22.Balanced c (P j) z.1 z.2}) atTop (𝓝 0) :=
  H22.mostly_of (P1755.Gap5_of h1 h3) (OpenRare_of h1 h3)

end CriticalFK.P1926
#print axioms CriticalFK.P1926.mostly
