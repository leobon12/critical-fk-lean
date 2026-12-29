import CriticalFK.P1925Plan
import CriticalFK.P2014
import CriticalFK.P2015
import CriticalFK.P2016
import CriticalFK.P2017
import CriticalFK.P2018
import CriticalFK.P2019
import CriticalFK.P2020
import CriticalFK.P2021Close
import CriticalFK.P2022
import CriticalFK.P1893Final

/-! The plan P1925 (the sum over the hidden data) with all its pieces put in. -/

theorem CriticalFK.P1925.Gap7_of : CriticalFK.H22.Gap7 :=
  CriticalFK.P1925.Gap7_plan CriticalFK.P2014.Gap1_of CriticalFK.P2015.Gap2_of CriticalFK.P2016.Gap3_of CriticalFK.P2017.Gap4_of CriticalFK.P2018.Gap5_of
    CriticalFK.P2019.Gap6_of CriticalFK.P2020.Gap7_of CriticalFK.P2021.Gap8_of CriticalFK.P2022.Gap9_of
    CriticalFK.P1980.Gap1_of CriticalFK.P1982.Gap2_of CriticalFK.P1983.Gap3_of CriticalFK.P1985.Gap5_of CriticalFK.P1986.Gap6_of CriticalFK.P1987.Gap7_of
    CriticalFK.P1988.Gap8_of CriticalFK.P1989.Gap9_of CriticalFK.P1981.Gap10_of

#print axioms CriticalFK.P1925.Gap7_of
