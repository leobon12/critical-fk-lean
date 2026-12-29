import CriticalFK.P1281
import CriticalFK.P1282Lifting
import CriticalFK.P1283
import CriticalFK.P1284Final
import CriticalFK.P1285
import CriticalFK.P1286
import CriticalFK.P1287Gluing
import CriticalFK.P1288
import CriticalFK.P506Joined
import CriticalFK.P506Plan

/-! The plan P506 with all its pieces put in. -/

theorem CriticalFK.P506.SegmentGeometryRealization_of
    (h1 : CriticalFK.I01.D10_2) :
    CriticalFK.I01.SegmentGeometryRealization :=
  (@CriticalFK.P506.SegmentGeometryRealization_plan h1 CriticalFK.P1281.Gap1_of CriticalFK.P1282.Gap2_of CriticalFK.P1283.Gap3_of CriticalFK.P1284.Gap4_of CriticalFK.P1285.Gap5_of CriticalFK.P1286.Gap6_of CriticalFK.P1287.Gap7_of CriticalFK.P1288.Gap8_of)
