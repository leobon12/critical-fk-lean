import CriticalFK.P599Exists
import CriticalFK.P1854Final

/-! `CriticalFK.I01.SurfaceFamilyExists` from named steps only: the clause `H18.RealizedExists` of the corrected definitions (K15) is put in with its proof (P1854). -/

theorem CriticalFK.P599.SurfaceFamilyExists_named
    (h1 : CriticalFK.I01.FiniteFanRealization)
    (h2 : CriticalFK.S48.FanMesh)
    (h3 : CriticalFK.S48.TreeExists)
    (h4 : CriticalFK.S48.FanExists)
    (h5 : CriticalFK.S48.FanTheorem)
    (h6 : CriticalFK.I01.MosaicLimitsExist)
    (h7 : CriticalFK.S08.P5_9)
    (h8 : CriticalFK.S48.LengthAgreement)
    (h9 : CriticalFK.S02.CLE4SphereLaw)
    (h10 : CriticalFK.S44.P5_3)
    (h11 : CriticalFK.S44.TourUnique)
    (h12 : CriticalFK.S44.Q13_fresh)
    (h13 : CriticalFK.S44.Q17_return)
    (h14 : CriticalFK.S44.Q17_clock)
    (h15 : CriticalFK.S44.Q13_dense)
    (h16 : CriticalFK.S44.R_coupling)
    (h17 : CriticalFK.S44.R_marked)
    (h18 : CriticalFK.S44.P5_3_mixed)
    (h19 : CriticalFK.S44.Q13_grid)
    (h20 : CriticalFK.S09.LabelInput_critical)
    (h21 : CriticalFK.S44.Q16_source)
    (h22 : CriticalFK.S43.U6_1a_signs)
    (h23 : CriticalFK.S10.P6_1)
    (h24 : CriticalFK.S10.U6_1h)
    (h25 : CriticalFK.S44.CritMap_exists)
    (h26 : CriticalFK.S44.R_jumpNodes)
    (h27 : CriticalFK.S44.Q13_fork)
    (h28 : CriticalFK.S44.R_lists)
    (h29 : CriticalFK.S44.Q13_target)
    (h30 : CriticalFK.S10.P5_7_line)
    (h31 : CriticalFK.S07.P5_7a) :
    CriticalFK.I01.SurfaceFamilyExists :=
  CriticalFK.P599.SurfaceFamilyExists_closed h1 h2 h3 h4 h5 h6 h7 h8 h9 (CriticalFK.P1854.RealizedExists_of h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h7 h9 h22 h23 h8 h24 h25 h26 h27 h28 h29 h30 h31)

#print axioms CriticalFK.P599.SurfaceFamilyExists_named
