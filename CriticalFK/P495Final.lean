import CriticalFK.P495Plan
import CriticalFK.P742
import CriticalFK.P743Resampling
import CriticalFK.P744
import CriticalFK.P745
import CriticalFK.P746
import CriticalFK.P747
import CriticalFK.P748
import CriticalFK.P749

/-! The plan P495 with all its pieces put in. -/

theorem CriticalFK.P495.SidesAlong_of
    (h1 : CriticalFK.S48.ExactPairs)
    (h2 : CriticalFK.S48.CollarTransfer)
    (h3 : CriticalFK.S48.BoundaryOrientation)
    (h4 : CriticalFK.S48.LengthAgreement)
    (h5 : CriticalFK.S08.P5_9)
    (h6 : CriticalFK.S02.CLE4SphereLaw)
    (h7 : CriticalFK.S03.U3_ring) :
    CriticalFK.S48.SidesAlong :=
  (@CriticalFK.P495.SidesAlong_plan CriticalFK.P742.Gap1_of CriticalFK.P743.Gap2_of CriticalFK.P744.Gap3_of CriticalFK.P745.Gap4_of CriticalFK.P746.Gap5_of CriticalFK.P747.Gap6_of CriticalFK.P748.Gap7_of CriticalFK.P749.Gap8_of h1 h2 h3 h4 h5 h6 h7)
