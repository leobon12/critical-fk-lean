import CriticalFK.P705Bit
import CriticalFK.P705Plan

/-! P705: the gaps 1, 2, 3 and 5 of `P705Plan.lean` are closed. -/
namespace CriticalFK.P705

theorem Gap1_of (hC : CriticalFK.S02.CLE4SphereLaw) (h9 : CriticalFK.S08.P5_9) : CriticalFK.P705.Gap1 := ReadingLimits_of hC h9
theorem Gap2_of (hC : CriticalFK.S02.CLE4SphereLaw) (h9 : CriticalFK.S08.P5_9) : CriticalFK.P705.Gap2 := DistinctAreas_of hC h9
theorem Gap3_of (hC : CriticalFK.S02.CLE4SphereLaw) (h9 : CriticalFK.S08.P5_9) : CriticalFK.P705.Gap3 := SidesLimit_of hC h9
theorem Gap5_of (hC : CriticalFK.S02.CLE4SphereLaw) (h9 : CriticalFK.S08.P5_9) : CriticalFK.P705.Gap5 := BlueLimit_of hC h9

/-- The conversion of ordinary kernels from the wall step `P545.Gap1` (P1432) and named steps. -/
theorem OrdinaryKernelConversion_of_wall (g : CriticalFK.P545.Gap1) (hf : CriticalFK.I01.SurfaceFamilyExists)
    (h8 : CriticalFK.I01.P8_5_surface) (hP : CriticalFK.S01.P2_9)
    (hconv : CriticalFK.I01.U8_2_conversion_actual) (h87 : CriticalFK.I01.P8_7_actual) (h6 : CriticalFK.S10.P6_1)
    (hU : CriticalFK.S10.U6_1b) (hh : CriticalFK.S10.U6_1h) (hC : CriticalFK.S02.CLE4SphereLaw) (h9 : CriticalFK.S08.P5_9)
    (hX : CriticalFK.I01.WholeWallExhaustion) : CriticalFK.I01.OrdinaryKernelConversion :=
  OrdinaryKernelConversion_plan g (OrdinarySurfaceCompanion_of hf h8 hP hC h9) hconv h87 h6 hU hh hC h9 hX

end CriticalFK.P705
#print axioms CriticalFK.P705.Gap1_of
#print axioms CriticalFK.P705.Gap2_of
#print axioms CriticalFK.P705.Gap3_of
#print axioms CriticalFK.P705.OrdinaryKernelConversion_of_wall
#print axioms CriticalFK.P705.Gap5_of
