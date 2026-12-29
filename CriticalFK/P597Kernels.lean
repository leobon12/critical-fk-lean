import CriticalFK.P597Plan
import CriticalFK.P886
import CriticalFK.P887Plan
import CriticalFK.P1784Close
import CriticalFK.P1785
import CriticalFK.P1825Close

/-! Lemma 7.21, the kernels: the plans P597 and P887 with all their pieces. -/
theorem CriticalFK.P597.L7_21_kernels_actual_of (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem)
    (hd : CriticalFK.I01.L7_15_dense_actual) (hfam : CriticalFK.I01.SurfaceFamilyExists)
    (hblk : CriticalFK.I01.SurfaceBlockExtractionExists) (hC : CriticalFK.I01.ChartsFromInput) (hR : CriticalFK.I01.L7_15_readers)
    (hf : CriticalFK.I01.U7_4_factorization_actual) (hB : CriticalFK.I01.BlockReadoutBorel) (h16 : CriticalFK.I01.L7_16_actual)
    (hN : CriticalFK.I01.CompletionLimitExists) (h21 : CriticalFK.I01.L7_21_actual) (h20 : CriticalFK.I01.L7_20_kernels_actual)
    (he : CriticalFK.I01.E7_2_embedded_actual) : CriticalFK.I01.L7_21_kernels_actual :=
  CriticalFK.P597.L7_21_kernels_actual_plan h21 h20 he CriticalFK.P886.Gap5_of
    (CriticalFK.P887.Gap6_plan (CriticalFK.P1784.Gap7_closed h1 h3 hfam hblk) (CriticalFK.P1785.Gap8_of h1 h3)
      (CriticalFK.P1825.Gap9_of h1 h3 hd) (CriticalFK.P1825.Gap10_of h1 h3 hd) hC hR hf hB h16 hN)
#print axioms CriticalFK.P597.L7_21_kernels_actual_of
