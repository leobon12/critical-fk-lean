import CriticalFK.H19Repair
import CriticalFK.P1490
import CriticalFK.P1493
import CriticalFK.P1487
import CriticalFK.P1485
import CriticalFK.P1486
import CriticalFK.P2106Level
import CriticalFK.P2107
import CriticalFK.P2009
import CriticalFK.P2010
import CriticalFK.P2013
import CriticalFK.P2012Final
import CriticalFK.P1491Plan
import CriticalFK.P2108
import CriticalFK.P2109

/-! The ordinary separator (Lemma 10.16 for the ordinary pair) from its proved pieces; open steps stand as named hypotheses. -/

theorem CriticalFK.P579.OrdinarySeparator_actual_of
    (t : CriticalFK.S48.TreeExists)
    (f : CriticalFK.S48.FanTheorem)
    (h : CriticalFK.I01.C8_4b)
    (hg : CriticalFK.I01.L8_2_similarity_actual)
    (hc : CriticalFK.I01.FieldCompanionExtension)
    (r1 : CriticalFK.S44.P5_3)
    (r2 : CriticalFK.S44.TourUnique)
    (r3 : CriticalFK.S44.Q13_fresh)
    (r4 : CriticalFK.S44.Q17_return)
    (r5 : CriticalFK.S44.Q17_clock)
    (r6 : CriticalFK.S44.Q13_dense)
    (r7 : CriticalFK.S44.R_coupling)
    (r8 : CriticalFK.S44.R_marked)
    (r9 : CriticalFK.S44.P5_3_mixed)
    (r10 : CriticalFK.S44.Q13_grid)
    (r11 : CriticalFK.S09.LabelInput_critical)
    (r12 : CriticalFK.S44.Q16_source)
    (r13 : CriticalFK.S08.P5_9)
    (r14 : CriticalFK.S02.CLE4SphereLaw)
    (r15 : CriticalFK.S43.U6_1a_signs)
    (r16 : CriticalFK.S10.P6_1)
    (r17 : CriticalFK.S48.LengthAgreement)
    (r18 : CriticalFK.S10.U6_1h)
    (r19 : CriticalFK.S44.CritMap_exists)
    (r20 : CriticalFK.S44.R_jumpNodes)
    (r21 : CriticalFK.S44.Q13_fork)
    (r22 : CriticalFK.S44.R_lists)
    (r23 : CriticalFK.S44.Q13_target)
    (r24 : CriticalFK.S10.P5_7_line)
    (r25 : CriticalFK.S07.P5_7a)
    (a1 : CriticalFK.I01.FiniteFanRealization)
    (a2 : CriticalFK.S48.FanMesh)
    (a3 : CriticalFK.I01.MosaicLimitsExist)
    (hex : CriticalFK.I01.OrdinaryExtractionExists)
    (hs : CriticalFK.I01.OrdinaryShortcutInput)
    (hl : CriticalFK.I01.QuantileLevelChange)
    (h98 : CriticalFK.I01.L9_8)
    (hge : CriticalFK.I01.E9_13_actual) :
    CriticalFK.I01.OrdinarySeparator_actual := by
  have hlab : CriticalFK.P1491.GapLabels := CriticalFK.P2010.GapLabels_of a2
  have hlev : CriticalFK.P1491.GapLevel := (CriticalFK.P2106.GapLevel_of t f h hg hc r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 r12 r13 r14 r15 r16 r17 r18 r19 r20 r21 r22 r23 r24 r25 a1 a2 a3 CriticalFK.P2107.Gap2_of CriticalFK.P2108.Gap3_of CriticalFK.P2109.Gap4_of)
  exact CriticalFK.H19.OrdinarySeparator_actual_repaired CriticalFK.P1490.GapLaw_of (CriticalFK.P1493.GapPorts_of hex hs hl h98) CriticalFK.P1487.GapDrawing_of
    (CriticalFK.P1491.GapMain_plan hlab hlev CriticalFK.P2012.GapMainLimit_of)
    (CriticalFK.P1491.GapHelper_plan hlab hlev CriticalFK.P2012.GapMainLimit_of CriticalFK.P2013.GapStartLimit_of CriticalFK.P2009.GapCompare_of)
    CriticalFK.P1485.GapCorridor_of CriticalFK.P1486.GapCut_of hge

#print axioms CriticalFK.P579.OrdinarySeparator_actual_of
