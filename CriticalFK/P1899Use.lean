import CriticalFK.P1868Plan
import CriticalFK.P1899Pools
import CriticalFK.P1899Main

/-! P1899: `P1868.Gap4_plan` with the repaired text of `P1868.Gap7`: it is enough for `P557.Gap4`. In place of `P1620.Gap1_of` stands `P1622.StandardBlocks`. -/
noncomputable section
open MeasureTheory ProbabilityTheory
namespace CriticalFK.P1899

/-- **`P557.Gap4`** from the repaired text; all other hypotheses are those of `P1868.Gap4_plan`. -/
theorem P557Gap4_of (hs : CriticalFK.P1622.StandardBlocks) (hX : CriticalFK.P1868.Installed) (hM : CriticalFK.P1868.SharedMixed)
    (hF : CriticalFK.I01.FieldInputMeasurable) (h2 : CriticalFK.I01.L7_20_kernels_actual)
    (h4 : CriticalFK.I01.SurfaceBlockExtractionExists) (h5 : CriticalFK.I01.ChartsFromInput) (h6 : CriticalFK.I01.ChartCutBorel)
    (h7 : CriticalFK.I01.BlockReadoutBorel) (t1 : CriticalFK.S48.TreeExists) (t2 : CriticalFK.S48.FanTheorem) (t3 : CriticalFK.S02.T1_1)
    (r1 : CriticalFK.S43.U6_1a) (r2 : CriticalFK.S43.U6_1a_signs) (r3 : CriticalFK.S02.CLE4SphereLaw)
    (r4 : CriticalFK.S10.U6_1c_disk) (r5 : CriticalFK.S10.U6_1c_removal) (r6 : CriticalFK.S10.P6_1) (r7 : CriticalFK.S08.P5_9)
    (s1 : CriticalFK.S44.Q13_chart) (s2 : CriticalFK.S44.Q13_fresh) (s3 : CriticalFK.S44.Q13_transport)
    (s4 : CriticalFK.S44.CritMap_exists) (s5 : CriticalFK.S44.Q13_trunk) (s6 : CriticalFK.S44.Q13_loops)
    (s7 : CriticalFK.S44.Q13_dense)
    (a1 : CriticalFK.P598.Gap1) (a2 : CriticalFK.P598.Gap2) (a3 : CriticalFK.P598.Gap3)
    (a6 : CriticalFK.K13.Gap6) (a7 : CriticalFK.K13.Gap7) (a8 : CriticalFK.K13.Gap8)
    (c5 : CriticalFK.P1622.TwinEntries) (c6 : CriticalFK.P1622.TwinKernels) (c9 : CriticalFK.P701.Gap9)
    (g1 : CriticalFK.K13.FairCoins) (g2 : CriticalFK.P1868.Gap2) (g3 : CriticalFK.P1868.Gap3) (g4 : CriticalFK.P1868.Gap4)
    (g5 : CriticalFK.P1868.Gap5) (g6 : CriticalFK.P1868.Gap6) (g7 : CriticalFK.P1899.StandardSlices) (g8 : CriticalFK.P1868.Gap8) :
    CriticalFK.P557.Gap4 :=
  catalogue_of hF h2 c9 h4 hX hM
    (pooledShells_of hF (P1868.rootPools r1 r2 r3 r4 r5 r6 r7 s1 s2 s3 s4 s5 s6 s7) (P1868.samplePools_plan hF g1 g2 g3 g4 g5 g6 g8) g7)
    (P1868.choiceFromKnows_of h5 hF a1 a2 a3 a6 a7 a8) (P599.SharedCharts_plan (P1468.Gap1_of t1 t2) (P1469.Gap2_of t1 t2) (P1470.Gap3_of t1 t2)
      (P1471.Gap4_of t1 t2) (P1472.Gap5_of t1 t2 t3 r3 r7) (P1473.Gap6_of t1 t2 t3 r7)
      (K14.P599Gap8 t1 t2 t3 r3 r7) h6 h7) hs c5 c6

end CriticalFK.P1899
#print axioms CriticalFK.P1899.P557Gap4_of
