import CriticalFK.P2032Names
import CriticalFK.P1899Plan

/-! P2032: **`P1899.Gap7`**, names of a common chart whose callers are among the first m addresses. The text of the plan is `P2032.Gap7` by definition; the proof is in `P2032Twin` and `P2032Names`. -/
namespace CriticalFK.P2032

theorem Gap7_of (hi : CriticalFK.I01.FieldInputMeasurable) (hT : CriticalFK.S48.TreeExists) (hF : CriticalFK.S48.FanTheorem) (h02 : CriticalFK.S02.T1_1) (h08 : CriticalFK.S08.P5_9) :
    CriticalFK.P1899.Gap7 := names_below hi hT hF h02 h08

end CriticalFK.P2032
#check (CriticalFK.P2032.Gap7_of : CriticalFK.I01.FieldInputMeasurable → CriticalFK.S48.TreeExists → CriticalFK.S48.FanTheorem → CriticalFK.S02.T1_1 → CriticalFK.S08.P5_9 → CriticalFK.P1899.Gap7)
#print axioms CriticalFK.P2032.Gap7_of
