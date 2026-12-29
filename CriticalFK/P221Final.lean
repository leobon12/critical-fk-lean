import CriticalFK.P221Callers
import CriticalFK.P221Plan
import CriticalFK.P734
import CriticalFK.P735
import CriticalFK.P736Final
import CriticalFK.P737
import CriticalFK.P738
import CriticalFK.P739
import CriticalFK.P740
import CriticalFK.P741

/-! The plan P221 with all its pieces put in. -/

theorem CriticalFK.P221.P6_11_crossing_of
    (h1 : CriticalFK.S02.CLE4SphereLaw)
    (h2 : CriticalFK.S10.P6_1)
    (h3 : CriticalFK.S10.U6_1b)
    (h4 : CriticalFK.S10.U6_1h)
    (h5 : CriticalFK.S11.L6_10)
    (h6 : CriticalFK.S10.L6_8)
    (h7 : CriticalFK.S10.P6_1_local) :
    CriticalFK.S11.P6_11_crossing :=
  (@CriticalFK.P221.P6_11_crossing_plan (@CriticalFK.P734.Gap1_of h1 h2) (@CriticalFK.P735.Gap2_of h3 h4) CriticalFK.P736.Gap3_of (@CriticalFK.P737.Gap4_of h2) (@CriticalFK.P738.Gap5_of h2) (@CriticalFK.P739.Gap6_of h1 h2) (@CriticalFK.P740.Gap7_of h3 h4) (@CriticalFK.P741.Gap8_of h4) h5 h6 h7)

theorem CriticalFK.P221.P6_11_of
    (h1 : CriticalFK.S02.CLE4SphereLaw)
    (h2 : CriticalFK.S10.P6_1)
    (h3 : CriticalFK.S10.U6_1b)
    (h4 : CriticalFK.S10.U6_1h)
    (h5 : CriticalFK.S11.L6_10)
    (h6 : CriticalFK.S10.L6_8)
    (h7 : CriticalFK.S10.P6_1_local) :
    CriticalFK.S11.P6_11 :=
  (@CriticalFK.P221.P6_11_plan (@CriticalFK.P734.Gap1_of h1 h2) (@CriticalFK.P735.Gap2_of h3 h4) CriticalFK.P736.Gap3_of (@CriticalFK.P737.Gap4_of h2) (@CriticalFK.P738.Gap5_of h2) (@CriticalFK.P739.Gap6_of h1 h2) (@CriticalFK.P740.Gap7_of h3 h4) (@CriticalFK.P741.Gap8_of h4) h5 h6 h7)
