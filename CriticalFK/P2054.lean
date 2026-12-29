import CriticalFK.P2036
import CriticalFK.P2037
import CriticalFK.P2038
import CriticalFK.P2005
import CriticalFK.P1993Plan
import CriticalFK.S44StatementsLine
import CriticalFK.P200Removal
import CriticalFK.P202Disk
import CriticalFK.P463Close
import CriticalFK.P463Transport
import CriticalFK.P545Products

/-! P2054: **`P1993.Gap1`**: births, coverings, level and finish hold for almost every exploration of every surface, also of exact size. It is the conjunction of the
general forms of P2036 (births), P2037 (coverings), P2038 (level) and P2005 (finish). -/
set_option autoImplicit false
noncomputable section
open MeasureTheory
namespace CriticalFK.P2054
open CriticalFK.P1993 (EveryKind)

/-- The good half: births, coverings, level. -/
theorem good_every (H : P1860.CutInputs) (C : P2037.Inputs) (hF : I01.FieldInputMeasurable) (h1 : S48.TreeExists) (h3 : S48.FanTheorem)
    (ht : S44.Q13_transport) (hc : S44.Q16_curve) : EveryKind fun r => ∀ A, P1552.Tour r A → P1552.Good r A := by
  intro κ Ω _ _ x T F L hx q hq
  filter_upwards [P2036.marks_every H hF h1 h3 hx.1 hq, P2037.coverings_every C hF hx.1 hq,
    P2038.level_every C.loops C.walls C.line ht hc C.clock κ Ω x hx.1 q hq] with r a b c A hA
  exact ⟨hA, (a A hA).births hA, b A hA, c A hA⟩

/-- **The task.** What is proved without hypotheses (`P460`, `P463`, `P1719`, `P200`, `P201`, `P202`, `P221`) is put in, and `I01.FieldInputMeasurable` by `P545.fieldInputs`. -/
theorem Gap1_of (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) (hC : CriticalFK.S02.CLE4SphereLaw) (h9 : CriticalFK.S08.P5_9)
    (h61 : CriticalFK.S10.P6_1) (hsg : CriticalFK.S43.U6_1a_signs) (hl : CriticalFK.S44.P5_7_line) (ha : CriticalFK.S44.P5_7a)
    (h53 : CriticalFK.S07.P5_3) (h53' : CriticalFK.S44.P5_3) (h57 : CriticalFK.S07.P5_7_repaired) (hm : CriticalFK.S44.P5_3_mixed)
    (hd : CriticalFK.S44.Q13_dense) (hk : CriticalFK.S44.Q17_clock) (hf : CriticalFK.S44.Q13_fork) (hc : CriticalFK.S44.Q16_curve)
    (hw : CriticalFK.S44.Q17_law) : CriticalFK.P1993.Gap1 := by
  have hF : I01.FieldInputMeasurable := P545.fieldInputs hC h61.1
  have hr : S44.CriticalReadout_measurable := P463.CriticalReadout_measurable_of P1719.critMap
  have hu := P201.U6_1a_new
  have H : P1860.CutInputs := ⟨h53, h53', h57, hm, hd, hk⟩
  have C : P2037.Inputs := ⟨hC, h9, h61, P202.U6_1c_disk_of hu, P200.U6_1c_removal_of, hsg, hu, P201.U6_2a_full, P221.L6_5_closed, hl, ha, h53', hm,
    hd, hk, hf, P1719.critMap, P460.Q13_trunk_of, P460.Q13_loops_of hu, P460.Q13_meet_of hu, hr, hw⟩
  intro κ Ω _ _ x T F L hx q hq
  filter_upwards [good_every H C hF h1 h3 P463.Q13_transport_of hc κ Ω x T F L hx q hq,
    P2005.finish_every ⟨H, hf, hl, ha, hr, hw, hC, h61⟩ hF κ Ω x T F L hx q hq] with r a b A hA
  exact ⟨a A hA, b A hA⟩

end CriticalFK.P2054
#print axioms CriticalFK.P2054.Gap1_of
