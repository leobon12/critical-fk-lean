import CriticalFK.P2083Gap2

/-! P2083: the two closing theorems. The hypotheses are named earlier statements only. -/
set_option autoImplicit false
namespace CriticalFK.P2083

/-- **Signs do not see the real field.** -/
theorem Gap1_of (hs : S43.U6_1a) (ht : S43.U6_1a_signs) (hC : S02.CLE4SphereLaw) (hd : S10.U6_1c_disk) (hr : S10.U6_1c_removal) (h6 : S10.P6_1) (h9 : S08.P5_9) :
    CriticalFK.P1990.Gap1 := apart_core ⟨hs,ht,hC,hd,hr,h6⟩ h9

/-- **One class of signs, kept by similarities.** -/
theorem Gap2_of (hs : S43.U6_1a) (ht : S43.U6_1a_signs) (hC : S02.CLE4SphereLaw) (hd : S10.U6_1c_disk) (hr : S10.U6_1c_removal) (h6 : S10.P6_1) (h9 : S08.P5_9)
    (m1 : S44.Q13_chart) (m2 : S44.Q13_fresh) (m3 : S44.Q13_transport) (m4 : S44.CritMap_exists) (m5 : S44.Q13_trunk) (m6 : S44.Q13_loops) (m7 : S44.Q13_dense) :
    CriticalFK.P1990.Gap2 := move_core ⟨hs,ht,hC,hd,hr,h6⟩ ⟨m1,m2,m3,m4,m5,m6,m7⟩ h9

end CriticalFK.P2083
#print axioms CriticalFK.P2083.Gap1_of
#print axioms CriticalFK.P2083.Gap2_of
