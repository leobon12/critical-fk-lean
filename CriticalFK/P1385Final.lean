import CriticalFK.P1383Final
/-! `P703.Gap4` (quarter turn for the shared input) is proved in `P1383Final`. -/
theorem CriticalFK.P1385.Gap4_of (t : CriticalFK.S48.TreeExists) (f : CriticalFK.S48.FanTheorem)
    (h : CriticalFK.I01.C8_4b) (hg : CriticalFK.I01.L8_2_similarity_actual)
    (hc : CriticalFK.I01.FieldCompanionExtension) : CriticalFK.P703.Gap4 := CriticalFK.P1383.Gap4Shared_final t f h hg hc
#print axioms CriticalFK.P1385.Gap4_of
