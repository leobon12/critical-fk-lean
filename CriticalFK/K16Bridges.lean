import CriticalFK.P1996Plan
import CriticalFK.P1998Special
import CriticalFK.P1998Plan
import CriticalFK.P1856Plan

/-! K16: the corrected texts of P1996 and P1856 are now the official ones. The piece `P1998.Gap9` from `P1996.Goal`; the steps `P701.MovingReadout`
(`P701.Gap9`) and `I01.L7_20_readout_actual` from the pieces of P1856. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.K16
open I01

theorem pieceSet_new {Ω : Type} [MeasurableSpace Ω] (x : RawSurfaceData Ω) (c : FiniteChartCode) (b : Fin c.blocks) (s : Ω × MosaicMarks) (r : ℕ) :
    P1996.pieceSet MosaicPiece.part x c b s r = P701.pieceSet x c b s r := by
  unfold P1996.pieceSet P701.pieceSet
  cases refineCode r <;> rfl

/-- The goal of P1996 is `P1998.Gap9`. -/
theorem goal_iff : CriticalFK.P1996.Goal ↔ CriticalFK.P1998.Gap9 := by
  unfold P1996.Goal P1996.Places P1998.Gap9 P1998.MovedPlaces
  simp only [pieceSet_new]

/-- `P1998.Gap9` from the five pieces of P1996. -/
theorem Gap9_plan (hi : CriticalFK.I01.FieldInputMeasurable) (hT : CriticalFK.S48.TreeExists) (hF : CriticalFK.S48.FanTheorem) (h1 : CriticalFK.P1996.Gap1)
    (h2 : CriticalFK.P1996.Gap2) (h3 : CriticalFK.P1996.Gap3) (h4 : CriticalFK.P1996.Gap4) (h5 : CriticalFK.P1996.Gap5) : CriticalFK.P1998.Gap9 :=
  goal_iff.1 (P1996.Goal_plan hi hT hF h1 h2 h3 h4 h5)

/-- The same places without a similarity. -/
theorem P1622Gap7_of (h : CriticalFK.P1996.Goal) : CriticalFK.P1622.Gap7 := P1998.gap7_of (goal_iff.1 h)

/-- The goal of P1856 is the official text. -/
theorem moving_iff : CriticalFK.P1856.MovingReadout ↔ CriticalFK.P701.MovingReadout := Iff.rfl

/-- `I01.L7_20_readout_actual` from the goal of P1856. -/
theorem L7_20_readout_of (h : CriticalFK.P1856.MovingReadout) : CriticalFK.I01.L7_20_readout_actual := P1856.L7_20_readout_of h

end CriticalFK.K16
#print axioms CriticalFK.K16.Gap9_plan
#print axioms CriticalFK.K16.P1622Gap7_of
#print axioms CriticalFK.K16.L7_20_readout_of
