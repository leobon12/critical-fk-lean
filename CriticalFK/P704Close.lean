import CriticalFK.P1831Close
import CriticalFK.P1833Main

/-! P704 (K18): Unit 8.7, parts (c) and (e), closed. The clause of K13 is `P589.surface_explored`, the free marks are `P1833.Gap8_of` (the proofs of `P1831.U8_7c_closed`, `U8_7e_closed` in `K15Closings`,
with the structure `P1831.Uses` unpacked into its named statements). -/
namespace CriticalFK.P704

/-- **Unit 8.7 (c)** from named earlier statements. -/
theorem U8_7c_actual_of
    (hTreeExists : CriticalFK.S48.TreeExists) (hFanTheorem : CriticalFK.S48.FanTheorem) (hCLE4SphereLaw : CriticalFK.S02.CLE4SphereLaw) (hT1_1 : CriticalFK.S02.T1_1)
    (hP5_9 : CriticalFK.S08.P5_9) (hP6_1 : CriticalFK.S10.P6_1) (hU6_1c_disk : CriticalFK.S10.U6_1c_disk) (hU6_1c_removal : CriticalFK.S10.U6_1c_removal)
    (hU6_1a : CriticalFK.S10.U6_1a) (hU6_2a : CriticalFK.S10.U6_2a) (hL6_5 : CriticalFK.S10.L6_5) (hP5_7_line : CriticalFK.S10.P5_7_line)
    (h43U6_1a : CriticalFK.S43.U6_1a) (hU6_1a_signs : CriticalFK.S43.U6_1a_signs) (hWholePlane : CriticalFK.S43.WholePlane)
    (hWholePlaneMobius : CriticalFK.S43.WholePlaneMobius) (hL4_4_limit : CriticalFK.S04.L4_4_limit) (hP5_3 : CriticalFK.S07.P5_3) (h44P5_3 : CriticalFK.S44.P5_3)
    (hP5_7_repaired : CriticalFK.S07.P5_7_repaired) (hP5_7 : CriticalFK.S44.P5_7) (hP5_7a : CriticalFK.S07.P5_7a) (hP5_3_mixed : CriticalFK.S44.P5_3_mixed)
    (hQ13_dense : CriticalFK.S44.Q13_dense) (hQ17_clock : CriticalFK.S44.Q17_clock) (hQ13_fork : CriticalFK.S44.Q13_fork)
    (hCritMap_exists : CriticalFK.S44.CritMap_exists) (hQ13_trunk : CriticalFK.S44.Q13_trunk) (hQ13_loops : CriticalFK.S44.Q13_loops)
    (hQ13_meet : CriticalFK.S44.Q13_meet) (hQ13_layer : CriticalFK.S44.Q13_layer) (hR_jumpNodes : CriticalFK.S44.R_jumpNodes)
    (hCriticalReadout_measurable : CriticalFK.S44.CriticalReadout_measurable) (hQ17_law : CriticalFK.S44.Q17_law) (hP2_9 : CriticalFK.S01.P2_9)
    (hFieldInputMeasurable : CriticalFK.I01.FieldInputMeasurable) (hP8_5_surface : CriticalFK.I01.P8_5_surface) (hL8_6 : CriticalFK.S16.L8_6)
    (hE3_1a : CriticalFK.S03.E3_1a) (hE3_1b : CriticalFK.S03.E3_1b) (hP5_16 : CriticalFK.S09.P5_16) (hP5_17 : CriticalFK.S09.P5_17) :
    CriticalFK.I01.U8_7c_actual := by
  have u : P1831.Uses := ⟨hTreeExists, hFanTheorem, hCLE4SphereLaw, hT1_1, hP5_9, hP6_1, hU6_1c_disk, hU6_1c_removal, hU6_1a, hU6_2a, hL6_5, hP5_7_line, h43U6_1a,
    hU6_1a_signs, hWholePlane, hWholePlaneMobius, hL4_4_limit, hP5_3, h44P5_3, hP5_7_repaired, hP5_7, hP5_7a, hP5_3_mixed, hQ13_dense, hQ17_clock, hQ13_fork,
    hCritMap_exists, hQ13_trunk, hQ13_loops, hQ13_meet, hQ13_layer, hR_jumpNodes, hCriticalReadout_measurable, hQ17_law, hP2_9⟩
  have k : P1831.Installed := fun _ _ _ _ hx => P589.surface_explored hx
  exact P1831.U8_7c_of u hFieldInputMeasurable hP8_5_surface hL8_6 hE3_1a hE3_1b hP5_16 hP5_17 (P1833.Gap8_of u.sphere u.whole) k

/-- **Unit 8.7 (e)** from named earlier statements. -/
theorem U8_7e_actual_of
    (hTreeExists : CriticalFK.S48.TreeExists) (hFanTheorem : CriticalFK.S48.FanTheorem) (hCLE4SphereLaw : CriticalFK.S02.CLE4SphereLaw) (hT1_1 : CriticalFK.S02.T1_1)
    (hP5_9 : CriticalFK.S08.P5_9) (hP6_1 : CriticalFK.S10.P6_1) (hU6_1c_disk : CriticalFK.S10.U6_1c_disk) (hU6_1c_removal : CriticalFK.S10.U6_1c_removal)
    (hU6_1a : CriticalFK.S10.U6_1a) (hU6_2a : CriticalFK.S10.U6_2a) (hL6_5 : CriticalFK.S10.L6_5) (hP5_7_line : CriticalFK.S10.P5_7_line)
    (h43U6_1a : CriticalFK.S43.U6_1a) (hU6_1a_signs : CriticalFK.S43.U6_1a_signs) (hWholePlane : CriticalFK.S43.WholePlane)
    (hWholePlaneMobius : CriticalFK.S43.WholePlaneMobius) (hL4_4_limit : CriticalFK.S04.L4_4_limit) (hP5_3 : CriticalFK.S07.P5_3) (h44P5_3 : CriticalFK.S44.P5_3)
    (hP5_7_repaired : CriticalFK.S07.P5_7_repaired) (hP5_7 : CriticalFK.S44.P5_7) (hP5_7a : CriticalFK.S07.P5_7a) (hP5_3_mixed : CriticalFK.S44.P5_3_mixed)
    (hQ13_dense : CriticalFK.S44.Q13_dense) (hQ17_clock : CriticalFK.S44.Q17_clock) (hQ13_fork : CriticalFK.S44.Q13_fork)
    (hCritMap_exists : CriticalFK.S44.CritMap_exists) (hQ13_trunk : CriticalFK.S44.Q13_trunk) (hQ13_loops : CriticalFK.S44.Q13_loops)
    (hQ13_meet : CriticalFK.S44.Q13_meet) (hQ13_layer : CriticalFK.S44.Q13_layer) (hR_jumpNodes : CriticalFK.S44.R_jumpNodes)
    (hCriticalReadout_measurable : CriticalFK.S44.CriticalReadout_measurable) (hQ17_law : CriticalFK.S44.Q17_law) (hP2_9 : CriticalFK.S01.P2_9)
    (hFieldInputMeasurable : CriticalFK.I01.FieldInputMeasurable) (hP8_5_surface : CriticalFK.I01.P8_5_surface) (hL8_6 : CriticalFK.S16.L8_6)
    (hE3_1a : CriticalFK.S03.E3_1a) (hE3_1b : CriticalFK.S03.E3_1b) (hP5_16 : CriticalFK.S09.P5_16) (hP5_17 : CriticalFK.S09.P5_17) :
    CriticalFK.I01.U8_7e_actual := by
  have u : P1831.Uses := ⟨hTreeExists, hFanTheorem, hCLE4SphereLaw, hT1_1, hP5_9, hP6_1, hU6_1c_disk, hU6_1c_removal, hU6_1a, hU6_2a, hL6_5, hP5_7_line, h43U6_1a,
    hU6_1a_signs, hWholePlane, hWholePlaneMobius, hL4_4_limit, hP5_3, h44P5_3, hP5_7_repaired, hP5_7, hP5_7a, hP5_3_mixed, hQ13_dense, hQ17_clock, hQ13_fork,
    hCritMap_exists, hQ13_trunk, hQ13_loops, hQ13_meet, hQ13_layer, hR_jumpNodes, hCriticalReadout_measurable, hQ17_law, hP2_9⟩
  have k : P1831.Installed := fun _ _ _ _ hx => P589.surface_explored hx
  exact P1831.U8_7e_of u hFieldInputMeasurable hP8_5_surface hL8_6 hE3_1a hE3_1b hP5_16 hP5_17 (P1833.Gap8_of u.sphere u.whole) k

end CriticalFK.P704
#print axioms CriticalFK.P704.U8_7c_actual_of
#print axioms CriticalFK.P704.U8_7e_actual_of
