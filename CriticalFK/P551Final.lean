import CriticalFK.P551Basic
import CriticalFK.P551Marking
import CriticalFK.P551Plan
import CriticalFK.P551Stabilizes
import CriticalFK.P962
import CriticalFK.P963
import CriticalFK.P964
import CriticalFK.P965Final
import CriticalFK.P966Reference
import CriticalFK.P967Disks
import CriticalFK.P967Final
import CriticalFK.P968
import CriticalFK.P969Closed

/-! The plan P551 with all its pieces put in. -/

theorem CriticalFK.P551.ChartCutBorel_of :
    CriticalFK.I01.ChartCutBorel :=
  CriticalFK.P967.cut_borel

theorem CriticalFK.P551.BlockReadoutBorel_of :
    CriticalFK.I01.BlockReadoutBorel :=
  CriticalFK.P967.readout_borel

theorem CriticalFK.P551.D7_14_extraction_actual_of
    (h1 : CriticalFK.S48.TreeExists)
    (h2 : CriticalFK.S48.FanTheorem) :
    CriticalFK.I01.D7_14_extraction_actual :=
  (@CriticalFK.P551.D7_14_extraction_actual_plan CriticalFK.P962.Gap1_of (@CriticalFK.P966.Gap5_of h1 h2) (@CriticalFK.P967.Gap6_of h1 h2))

theorem CriticalFK.P551.BlockExtractionExists_of
    (h1 : CriticalFK.S48.TreeExists)
    (h2 : CriticalFK.S48.FanTheorem)
    (h3 : CriticalFK.I01.MosaicLimitsExist) :
    CriticalFK.I01.BlockExtractionExists :=
  (@CriticalFK.P551.BlockExtractionExists_plan CriticalFK.P962.Gap1_of CriticalFK.P963.Gap2_of (@CriticalFK.P964.Gap3_of h1 h2) (@CriticalFK.P965.Gap4_of h1 h2) (@CriticalFK.P966.Gap5_of h1 h2) (@CriticalFK.P967.Gap6_of h1 h2) CriticalFK.P968.Gap7_of (@CriticalFK.P969.Gap8_of h3 h1 h2))
