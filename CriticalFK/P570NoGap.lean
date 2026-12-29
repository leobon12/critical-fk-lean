import CriticalFK.P570Transport
import CriticalFK.P570Expected
import CriticalFK.P570Eligible
import CriticalFK.I01TopActualGap

/-! P9.7 without gap on standard Borel sample spaces, pp.167--170: the two counts together. -/
noncomputable section
namespace CriticalFK.P570

theorem P9_7_no_gap_standard_of_covers (h6 : CriticalFK.I01.L9_6_actual) (hj : CriticalFK.I01.U9_5c_joint_actual)
    (hv : CriticalFK.I01.Visits_actual) (ha : CriticalFK.I01.U9_5a_actual)
    (hs : CoverInput) : CriticalFK.I01.P9_7_no_gap_standard :=
  CriticalFK.I01.P9_7_no_gap_standard_of hv hj (E9_10_actual_of h6 hj hv ha) (U9_5b_actual_of h6 hj hv ha)
    (E9_11_of_covers h6 hj hv ha hs)

theorem P9_7_no_gap_standard_of (h6 : CriticalFK.I01.L9_6_actual) (hj : CriticalFK.I01.U9_5c_joint_actual)
    (hv : CriticalFK.I01.Visits_actual) (ha : CriticalFK.I01.U9_5a_actual)
    (hs : CriticalFK.I01.OrdinaryShortcutInput) : CriticalFK.I01.P9_7_no_gap_standard :=
  P9_7_no_gap_standard_of_covers h6 hj hv ha (coverInput_of hs)

end CriticalFK.P570
