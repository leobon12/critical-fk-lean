import CriticalFK.P622
import CriticalFK.P622Plan
import CriticalFK.P902
import CriticalFK.P903
import CriticalFK.P904
import CriticalFK.P905
import CriticalFK.P906

/-! The plan P622 with all its pieces put in. -/

theorem CriticalFK.P622.E5_valid_of :
    CriticalFK.S49.E5_valid :=
  (@CriticalFK.P622.E5_valid_plan CriticalFK.P902.Gap1_of CriticalFK.P903.Gap2_of CriticalFK.P904.Gap3_of CriticalFK.P905.Gap4_of CriticalFK.P906.Gap5_of)
