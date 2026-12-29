import CriticalFK.P864Geometry
import CriticalFK.P864BoundaryTest

/-! An assembly for P550.Gap1. The text asks for a clean sample
(`I01.CleanAt`), so the former Gap3 (constant ownership) is proved:
`P864.groupsLocalized_of` in P864Geometry. Two discrete pieces are left. -/
noncomputable section
namespace CriticalFK.P864

/-- Stabilize chartMarkKeys for an eventually admissible fixed schedule.
Use PrimaryLabels (I01DefsPrimaryExtraction), poolBirth and targetPoolIndex
(I01DefsSlotChart), and the endpoint exclusions of S08.P5_11. Induct over
the finite request addresses and first eligible pool entries. No buffer or
interface readers occur. P551.Gap3, already assigned to P964, is a stronger
product-law version: transfer it by MeasureTheory.ae_ae_of_ae_prod. -/
def Gap1 : Prop := KeysStable

/-- Stabilize the ports, transport ranks/signs, and row queries for fixed groups.
Use the finite interface readers in I01DefsSlotChart/I01DefsChartCompiler,
HasMosaicLimits, PrimaryLabels, and FiniteFanRealization; exclude endpoint
and jump ties before identifying the finitely many branch comparisons.
No geometric ownership or mark-key stability is requested. P551.Gap4,
assigned to P965, implies this by ae_ae_of_ae_prod and eventual admissibility. -/
def Gap2 : Prop := BoundariesStable

theorem Gap1_plan (h1 : Gap1) (h2 : Gap2) : CriticalFK.P550.Gap1 :=
  Gap1_of_parts h1 h2 groupsLocalized_of

/-- Only the two intrinsic discrete obligations remain with regular buffers. -/
theorem regularGap1_plan (h1 : Gap1) (h2 : Gap2) : RegularGap1 :=
  RegularGap1_plan h1 h2

#print axioms Gap1_plan
#print axioms regularGap1_plan
end CriticalFK.P864
