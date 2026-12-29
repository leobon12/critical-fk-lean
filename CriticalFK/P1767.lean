import CriticalFK.P1767Final
import CriticalFK.P1855Fair

/-! P1767: **`K13.InteriorContents`** from named earlier statements only. -/

theorem CriticalFK.P1767.InteriorContents_of (hT : CriticalFK.S02.T1_1) (hC : CriticalFK.S02.CLE4SphereLaw) (h9 : CriticalFK.S08.P5_9)
    (h6 : CriticalFK.S10.P6_1) (hs : CriticalFK.S43.U6_1a_signs) (hM : CriticalFK.S43.WholePlaneMobius) (h5 : CriticalFK.S44.P5_3)
    (hl : CriticalFK.S44.Q13_loops) (hm : CriticalFK.S44.Q13_meet) (hd : CriticalFK.S44.Q13_dense) (hc : CriticalFK.S44.Q17_clock)
    (hJ : CriticalFK.S44.R_jumpNodes) (hy : CriticalFK.S44.Q13_layer) (k1 : CriticalFK.S44.Q13_chart) (k2 : CriticalFK.S44.Q13_fresh)
    (k3 : CriticalFK.S44.Q13_transport) (k4 : CriticalFK.S44.CritMap_exists) (k5 : CriticalFK.S44.Q13_trunk)
    (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) : CriticalFK.K13.InteriorContents := by
  have h0 : CriticalFK.S10.U6_1a := CriticalFK.P201.U6_1a_new
  have H : CriticalFK.P1761.WallInputs := ⟨h0,hs,hC,CriticalFK.P202.U6_1c_disk_of h0,CriticalFK.P200.U6_1c_removal_of,h6⟩
  refine CriticalFK.P1767.from_fair (fun Ω _ x hx q hq => ?_) hT hC h9 h6 hs hM h5 hl hm hd hc hJ hy h1 h3
  have iC : ProbabilityTheory.IsMarkovKernel CriticalFK.I01.fieldCompanionKernel := (CriticalFK.P513.FieldCompanionExtension_of hC h6.1).1
  have iP : ProbabilityTheory.IsMarkovKernel (CriticalFK.P705.paintedKernel .marks) := inferInstance
  have iΛ : MeasureTheory.IsProbabilityMeasure (CriticalFK.I01.inputLaw x) := CriticalFK.K13.surface_finite hx
  exact CriticalFK.P1855.Fair.fairBits_of H h9 ⟨k1,k2,k3,k4,k5,hl,hd⟩ hx hq

#print axioms CriticalFK.P1767.InteriorContents_of
