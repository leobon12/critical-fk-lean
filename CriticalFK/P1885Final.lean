import CriticalFK.P1885Plan
import CriticalFK.P1932
import CriticalFK.P1933
import CriticalFK.P1934
import CriticalFK.P1935
import CriticalFK.P1936
import CriticalFK.P1937
import CriticalFK.P1938
import CriticalFK.P1939

/-! The plan P1885 with all its pieces put in. -/

theorem CriticalFK.P1885.Gap3_of
    (h1 : CriticalFK.S48.TreeExists)
    (h2 : CriticalFK.S48.FanTheorem) :
    CriticalFK.P1801.Gap3 :=
  (@CriticalFK.P1885.Gap3_plan h1 h2 CriticalFK.P1932.Gap1_of CriticalFK.P1933.Gap2_of CriticalFK.P1934.Gap3_of CriticalFK.P1935.Gap4_of CriticalFK.P1936.Gap5_of CriticalFK.P1937.Gap6_of CriticalFK.P1938.Gap7_of CriticalFK.P1939.Gap8_of)
