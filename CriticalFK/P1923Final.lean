import CriticalFK.P1923Plan
import CriticalFK.P1955
import CriticalFK.P1956
import CriticalFK.P1957
import CriticalFK.P1958
import CriticalFK.P1959
import CriticalFK.P1960Final
import CriticalFK.P1961
import CriticalFK.P1962

/-! The plan P1923 with all its pieces put in. -/

theorem CriticalFK.P1923.Gap5_of :
    CriticalFK.H22.Gap5 :=
  (@CriticalFK.P1923.Gap5_plan CriticalFK.P1955.Gap1_of CriticalFK.P1956.Gap2_of CriticalFK.P1957.Gap3_of CriticalFK.P1958.Gap4_of CriticalFK.P1959.Gap5_of CriticalFK.P1960.Gap6_of CriticalFK.P1961.Gap7_of CriticalFK.P1962.Gap8_of)
