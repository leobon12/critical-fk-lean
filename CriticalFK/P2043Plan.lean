import CriticalFK.P2043Close
import CriticalFK.P2005
import CriticalFK.P2006Final
import CriticalFK.P2054
import CriticalFK.P2057Close

/-! P2043: **the two goals from the open pieces of the neighbouring plans** (this file has no gaps of its own). All pieces which are proved are put in: `P1552.Gap7` (P2042), `P1553.Gap1` (P2005), `P1553.Gap2` (P2006),
`P1993.Gap1` (P2054), `P1993.Gap4` (P2057), `P1993.Gap6` (P2042). Open: `P1552.Gap5` (P2040), `P1552.Gap6` (P2041), `P1553.Gap3` (P2007); `P1993.Gap5` (pieces of P2058), `P1993.Gap8` (P2008). None of these uses
`Children`, so there is no circle. -/

theorem CriticalFK.P2043.Gap8_plan (g5 : CriticalFK.P1552.Gap5) (g6 : CriticalFK.P1552.Gap6) (e3 : CriticalFK.P1553.Gap3)
    (hT : CriticalFK.S02.T1_1) (hC : CriticalFK.S02.CLE4SphereLaw) (h9 : CriticalFK.S08.P5_9) (h61 : CriticalFK.S10.P6_1) (h68 : CriticalFK.S10.L6_8) (hl : CriticalFK.S10.P5_7_line)
    (hsg : CriticalFK.S43.U6_1a_signs) (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) (h53 : CriticalFK.S07.P5_3) (ha : CriticalFK.S07.P5_7a) (h57 : CriticalFK.S07.P5_7_repaired)
    (h53' : CriticalFK.S44.P5_3) (hm : CriticalFK.S44.P5_3_mixed) (hd : CriticalFK.S44.Q13_dense) (hk : CriticalFK.S44.Q17_clock) (hf : CriticalFK.S44.Q13_fork) (hw : CriticalFK.S44.Q17_law)
    (hJ : CriticalFK.S44.R_jumpNodes) : CriticalFK.P1552.Gap8 := by
  have hF : CriticalFK.I01.FieldInputMeasurable := CriticalFK.P545.fieldInputs hC h61.1
  have hr : CriticalFK.S44.CriticalReadout_measurable := CriticalFK.P463.CriticalReadout_measurable_of CriticalFK.P1719.critMap
  exact CriticalFK.P2043.Gap8_from ⟨⟨⟨⟨h53,h53',h57,hm,hd,hk⟩,hr,hw⟩,hJ,hC,h61⟩,hsg,h1,h3,hT,h9,hf,ha⟩ g5 g6 (CriticalFK.P2042.Gap7_of hJ hC h61 h53 h53' h57 hm hd hk hr hw)
    (CriticalFK.P2005.Gap1_of hF h53 h53' h57 hm hd hk hf hl ha hr hw hC h61) (CriticalFK.P2006.Gap2_of hF hC h9 h61 hsg hl ha h53' hm hd hk hf hr hw h68) e3

theorem CriticalFK.P2043.Gap7_plan (g5 : CriticalFK.P1993.Gap5) (g8 : CriticalFK.P1993.Gap8)
    (hT : CriticalFK.S02.T1_1) (hC : CriticalFK.S02.CLE4SphereLaw) (h9 : CriticalFK.S08.P5_9) (h61 : CriticalFK.S10.P6_1)
    (hsg : CriticalFK.S43.U6_1a_signs) (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) (h53 : CriticalFK.S07.P5_3) (ha : CriticalFK.S07.P5_7a) (h57 : CriticalFK.S07.P5_7_repaired)
    (h53' : CriticalFK.S44.P5_3) (hm : CriticalFK.S44.P5_3_mixed) (hd : CriticalFK.S44.Q13_dense) (hk : CriticalFK.S44.Q17_clock) (hf : CriticalFK.S44.Q13_fork) (hw : CriticalFK.S44.Q17_law)
    (hJ : CriticalFK.S44.R_jumpNodes) (hl' : CriticalFK.S44.P5_7_line) (ha' : CriticalFK.S44.P5_7a) (hc : CriticalFK.S44.Q16_curve) (m2 : CriticalFK.S44.Q13_fresh) : CriticalFK.P1993.Gap7 := by
  have hr : CriticalFK.S44.CriticalReadout_measurable := CriticalFK.P463.CriticalReadout_measurable_of CriticalFK.P1719.critMap
  exact CriticalFK.P2043.Gap7_from ⟨⟨⟨⟨h53,h53',h57,hm,hd,hk⟩,hr,hw⟩,hJ,hC,h61⟩,hsg,h1,h3,hT,h9,hf,ha⟩ m2 (CriticalFK.P2054.Gap1_of h1 h3 hC h9 h61 hsg hl' ha' h53 h53' h57 hm hd hk hf hc hw)
    (CriticalFK.P2057.Gap4_of hJ hC h61 h53 h53' h57 hm hd hk) g5 (CriticalFK.P2042.Gap6_of hJ hC h61 h53 h53' h57 hm hd hk hr hw hsg m2) g8

#print axioms CriticalFK.P2043.Gap8_plan
#print axioms CriticalFK.P2043.Gap7_plan
