import CriticalFK.P1893Plan
import CriticalFK.P1980
import CriticalFK.P1981
import CriticalFK.P1982
import CriticalFK.P1983Use
import CriticalFK.P1984Main
import CriticalFK.P1985
import CriticalFK.P1986
import CriticalFK.P1987Final
import CriticalFK.P1988
import CriticalFK.P1989

/-! The plan P1893 with all its pieces put in. -/

theorem CriticalFK.P1893.Surgery_of :
    CriticalFK.P1893.Surgery :=
  (@CriticalFK.P1893.Surgery_plan CriticalFK.P1980.Gap1_of CriticalFK.P1982.Gap2_of CriticalFK.P1983.Gap3_of CriticalFK.P1984.Gap4_of CriticalFK.P1985.Gap5_of CriticalFK.P1986.Gap6_of CriticalFK.P1987.Gap7_of CriticalFK.P1988.Gap8_of CriticalFK.P1989.Gap9_of CriticalFK.P1981.Gap10_of)
