import CriticalFK.K13Plan
import CriticalFK.P1855Pos
import CriticalFK.P1855Fair

/-! P1855: `K13.Gap3` (= `K13.Explored_of`): an exploration of the tree gives the exploration kernel of `P1761.Explored`. The assembly
`explored_core` needs a good set of explorations (`goodSet_of`), fair directions (`Fair.fairBits_of`), the dictionary between callers and loops
(`worded_of`) and that the loops in a window are read there (`loopsNear_of`). -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint

/-- **The clause gives `P1761.Explored`.** -/
theorem CriticalFK.P1855.Gap3_of (hC : CriticalFK.S02.CLE4SphereLaw) (hT : CriticalFK.S02.T1_1) (h9 : CriticalFK.S08.P5_9) (h6 : CriticalFK.S10.P6_1)
    (hs : CriticalFK.S43.U6_1a_signs) (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) (h5 : CriticalFK.S44.P5_3)
    (hl : CriticalFK.S44.Q13_loops) (hm : CriticalFK.S44.Q13_meet) (hd : CriticalFK.S44.Q13_dense) (hc : CriticalFK.S44.Q17_clock)
    (hJ : CriticalFK.S44.R_jumpNodes) (hy : CriticalFK.S44.Q13_layer) (a1 : CriticalFK.S44.Q13_chart) (a2 : CriticalFK.S44.Q13_fresh)
    (a3 : CriticalFK.S44.Q13_transport) (a4 : CriticalFK.S44.CritMap_exists) (a5 : CriticalFK.S44.Q13_trunk) : CriticalFK.K13.Gap3 := by
  intro Ω _ x hx ⟨q, hq⟩
  have hf := CriticalFK.P513.FieldCompanionExtension_of hC h6.1
  have : IsMarkovKernel CriticalFK.I01.fieldCompanionKernel := hf.1
  have hP := CriticalFK.K13.surface_finite hx
  have H : CriticalFK.P1761.WallInputs := ⟨CriticalFK.P201.U6_1a_new, hs, hC, CriticalFK.P202.U6_1c_disk_of CriticalFK.P201.U6_1a_new,
    CriticalFK.P200.U6_1c_removal_of, h6⟩
  obtain ⟨S, hG, hS⟩ := CriticalFK.P1855.goodSet_of h1 h3 hT h9 hC h6 hs h5 hl hm hd hc hJ hy hx hq
  exact CriticalFK.P1855.explored_core hq hG hS (CriticalFK.P1855.Fair.fairBits_of H h9 ⟨a1, a2, a3, a4, a5, hl, hd⟩ hx hq)
    (CriticalFK.P1855.worded_of hC h9 h6 hs hx hP (CriticalFK.K13.surface_onSphere hx) hq) (CriticalFK.P1855.loopsNear_of hC h6 hx)

#print axioms CriticalFK.P1855.Gap3_of
