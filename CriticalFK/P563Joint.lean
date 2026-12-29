import CriticalFK.H22Plan
import CriticalFK.K15Closings
import CriticalFK.P1920Final
import CriticalFK.P1921Main
import CriticalFK.P1922
import CriticalFK.P1923Final
import CriticalFK.P1924Main
import CriticalFK.P1925Final
import CriticalFK.P1893Final
import CriticalFK.P1752Close
import CriticalFK.P1753
import CriticalFK.P1754
import CriticalFK.P1755
import CriticalFK.P1756
import CriticalFK.P1757
import CriticalFK.P1402Plan
import CriticalFK.P1403Close
import CriticalFK.P1404Limit
import CriticalFK.P1405
import CriticalFK.P1406
import CriticalFK.P1407Final
import CriticalFK.P1299Plan
import CriticalFK.P1297Final
import CriticalFK.P1298Final
import CriticalFK.P1301
import CriticalFK.P1593
import CriticalFK.P1594
import CriticalFK.P1595Final
import CriticalFK.P1596
import CriticalFK.P1597Main
import CriticalFK.P1598
import CriticalFK.P1611
import CriticalFK.P1300Plan
import CriticalFK.P563Plan

/-! Lemma 7.4 for the actual charts: the completion limits and the joint law, from the proved pieces (map surgery P1893, sum over the hidden data P1925, spreads P1752). Named steps used:
existence of the limit tree, the fan theorem, and the Borel readings of blocks and cuts. -/

theorem CriticalFK.P563.fixedMarks : CriticalFK.H22.FixedMarks :=
  CriticalFK.H22.repaired_plan CriticalFK.P1920.Gap1_of CriticalFK.P1921.Gap2_of (CriticalFK.P1893.exchange_of CriticalFK.P1893.Surgery_of)
    CriticalFK.P1922.Gap4_of CriticalFK.P1923.Gap5_of CriticalFK.P1924.Gap6_of CriticalFK.P1925.Gap7_of

theorem CriticalFK.P563.sum_marks : CriticalFK.P1402.Gap1 := CriticalFK.H22.Gap1_installed CriticalFK.P563.fixedMarks

theorem CriticalFK.P563.likelihood (t : CriticalFK.S48.TreeExists) (f : CriticalFK.S48.FanTheorem) : CriticalFK.P1299.Gap1 :=
  CriticalFK.P1402.Gap1_plan CriticalFK.P563.sum_marks CriticalFK.P1752.Gap2_closed CriticalFK.P1753.Gap3_of CriticalFK.P1754.Gap4_of
    (CriticalFK.P1755.Gap5_of t f) CriticalFK.P1756.Gap6_of CriticalFK.P1757.Gap7_of

theorem CriticalFK.P563.CompletionLimitExists_of
    (t : CriticalFK.S48.TreeExists)
    (f : CriticalFK.S48.FanTheorem)
    (hB : CriticalFK.I01.BlockReadoutBorel)
    (hcb : CriticalFK.I01.ChartCutBorel) :
    CriticalFK.I01.CompletionLimitExists :=
  CriticalFK.P563.CompletionLimitExists_plan (CriticalFK.P1297.Gap1_of hB) (CriticalFK.P1298.Gap2_of hB)
    (CriticalFK.P1299.Gap3_plan hB hcb (CriticalFK.P563.likelihood t f) (CriticalFK.P1403.Gap2_of t f) (CriticalFK.P1404.Gap3_of t f)
      CriticalFK.P1405.Gap4_of CriticalFK.P1406.Gap5_of CriticalFK.P1407.Gap6_of)

theorem CriticalFK.P563.U7_4_joint_actual_of
    (t : CriticalFK.S48.TreeExists)
    (f : CriticalFK.S48.FanTheorem)
    (hB : CriticalFK.I01.BlockReadoutBorel) :
    CriticalFK.I01.U7_4_joint_actual :=
  CriticalFK.P563.U7_4_joint_actual_plan
    (CriticalFK.P1300.Gap4_final_plan hB CriticalFK.P563.sum_marks CriticalFK.P1752.Gap2_closed CriticalFK.P1753.Gap3_of CriticalFK.P1754.Gap4_of
      (CriticalFK.P1755.Gap5_of t f) CriticalFK.P1756.Gap6_of (CriticalFK.P1611.Gap7_of t f) (CriticalFK.P1593.Gap1_of t f) CriticalFK.P1594.Gap2_of
      CriticalFK.P1595.Gap3_of CriticalFK.P1596.Gap4_of CriticalFK.P1597.Gap5_of CriticalFK.P1598.Gap6_of)
    CriticalFK.P1301.Gap5_of

#print axioms CriticalFK.P563.CompletionLimitExists_of
#print axioms CriticalFK.P563.U7_4_joint_actual_of
