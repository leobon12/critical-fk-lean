import CriticalFK.P1948Repair
import CriticalFK.P1768Plan

/-! P1948: `P1768.SharedWall_plan` (that is `P545.Gap1`) with the repaired text `Readout` in the place of `P1768.Gap1`. -/
noncomputable section
namespace CriticalFK.P1948
open I01 P1768

theorem SharedWall_repaired (h1 : Readout) (h2 : P1768.Gap2) (h3 : P1768.Gap3)
    (hI : P1586.Gap1) (hB : SurfaceBlockExtractionExists) (hC : ChartsFromInput) (hi : FieldInputMeasurable) (hT : S48.TreeExists)
    (hF : S48.FanTheorem) (hE : PrimaryExtractionExists) (hM : MosaicLimitsExist) (hS : S02.T1_1) (h9 : S08.P5_9) : P545.Gap1 :=
  sharedWall_of hi hI h3 (turnFree_of h1 h2 hB hC (disksShown_all hT hF hE hM hS h9))

end CriticalFK.P1948
#print axioms CriticalFK.P1948.SharedWall_repaired
