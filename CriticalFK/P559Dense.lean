import CriticalFK.P559Plan
import CriticalFK.P1290Gap2
import CriticalFK.P1291
import CriticalFK.P1292Close

/-! Lemma 7.15, dense family of payload marks: all pieces of `P559Plan` for this step put in. -/
namespace CriticalFK.P559

theorem L7_15_dense_actual_of (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem)
    (hB : CriticalFK.I01.BlockReadoutBorel) (hC : CriticalFK.I01.ChartCutBorel) (hr : CriticalFK.S08.P5_11)
    (ha : CriticalFK.S09.P5_17) (hb : CriticalFK.I01.L7_15_birth_keys_actual) (hf : CriticalFK.I01.FiniteFanRealization) :
    CriticalFK.I01.L7_15_dense_actual :=
  L7_15_dense_actual_plan P1290.Gap2_of (P1291.Gap3_of h1 h3 hB hC) P1292.Gap4_of hr ha hb hf

end CriticalFK.P559
#print axioms CriticalFK.P559.L7_15_dense_actual_of
