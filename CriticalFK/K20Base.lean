import CriticalFK.K20Kernels
import CriticalFK.P1998Use
import CriticalFK.P1995Weyl
import CriticalFK.P1995Use
import CriticalFK.P1899Use
import CriticalFK.P1548Use
import CriticalFK.P1550Bridge
import CriticalFK.P1761User
import CriticalFK.K13Users
import CriticalFK.K14Closings
import CriticalFK.P2067Charts
import CriticalFK.P1990Final
import CriticalFK.P1991

/-! K20: small links between the finished plans: projections of `IsSurface`, bundles of named steps, and the uses in which a text was replaced by a repaired one. -/
noncomputable section
open MeasureTheory ProbabilityTheory
namespace CriticalFK.K20

/-- The clause of K13 stands in `IsSurface` (three names for one projection). -/
theorem installed_twins : CriticalFK.P1622.Installed := fun _ _ _ _ hx => P589.surface_explored hx
theorem installed_pools : CriticalFK.P1868.Installed := fun _ _ _ _ hx => P589.surface_explored hx

theorem cutInputs (a1 : CriticalFK.S07.P5_3) (a2 : CriticalFK.S44.P5_3) (a3 : CriticalFK.S07.P5_7_repaired) (a4 : CriticalFK.S44.P5_3_mixed)
    (a5 : CriticalFK.S44.Q13_dense) (a6 : CriticalFK.S44.Q17_clock) : CriticalFK.P1860.CutInputs := ⟨a1, a2, a3, a4, a5, a6⟩

/-- `P1622.TwinBalls` with the repaired twins, from the pieces under their registered names. -/
theorem TwinBalls_of (hi : CriticalFK.I01.FieldInputMeasurable) (HC : CriticalFK.P1860.CutInputs) (g4 : CriticalFK.P1998.Gap4) (g5 : CriticalFK.P1998.Gap5)
    (g6 : CriticalFK.P1998.Gap6) (g7 : CriticalFK.P1998.Gap7) (h5 : CriticalFK.P2067.ChartsNormal) (g8 : CriticalFK.P1995.RootedTwins) (g9 : CriticalFK.P1998.Gap9)
    (g10 : CriticalFK.P1998.Gap10) : CriticalFK.P1622.TwinBalls := P1995.balls_of_rooted hi HC g4 g5 g6 g7 h5 g8 g9 g10

/-- **`I01.L7_26_actual`** from the repaired texts (`P1622.L7_26_of_twins`; the two texts are one term). -/
theorem L7_26_of_twins (hc : CriticalFK.P1622.StandardBlocks) (hv : CriticalFK.P1621.PairReaders) (hs : CriticalFK.P1622.TwinWeyl)
    (he : CriticalFK.P1622.TwinEntries) (h20 : CriticalFK.I01.L7_20_readout_actual) (h21 : CriticalFK.I01.L7_21_kernels_actual)
    (hi : CriticalFK.I01.FieldInputMeasurable) : CriticalFK.I01.L7_26_actual := P1622.L7_26_of_twins hc hv installed_twins hs he h20 h21 hi

/-- `P1868.ChoiceFromKnows` with `P1548.Gap3` in place of the false `P598.Gap3`. -/
theorem choice_of (h2 : CriticalFK.I01.FieldInputMeasurable) (g1 : CriticalFK.P598.Gap1) (g3 : CriticalFK.P1548.Gap3) (g6 : CriticalFK.K13.Gap6)
    (g7 : CriticalFK.K13.Gap7) (g8 : CriticalFK.K13.Gap8) : CriticalFK.P1868.ChoiceFromKnows :=
  fun Ω _ x T F L hb q hq K U hKc hKU hroom κ hj hK => P1548.choiceFromKnows_of h2 g1 g3 g6 g7 g8 Ω x T F L hb q hq K U hKc hKU hroom κ hj hK

/-- **`P557.Gap4`**: `P1899.P557Gap4_of` with `P1548.Gap3` in place of `P598.Gap3`, and the two clauses put in. -/
theorem P557Gap4_of (hs : CriticalFK.P1622.StandardBlocks)
    (hF : CriticalFK.I01.FieldInputMeasurable) (h2 : CriticalFK.I01.L7_20_kernels_actual)
    (h4 : CriticalFK.I01.SurfaceBlockExtractionExists) (h6 : CriticalFK.I01.ChartCutBorel)
    (h7 : CriticalFK.I01.BlockReadoutBorel) (t1 : CriticalFK.S48.TreeExists) (t2 : CriticalFK.S48.FanTheorem) (t3 : CriticalFK.S02.T1_1)
    (r1 : CriticalFK.S43.U6_1a) (r2 : CriticalFK.S43.U6_1a_signs) (r3 : CriticalFK.S02.CLE4SphereLaw)
    (r4 : CriticalFK.S10.U6_1c_disk) (r5 : CriticalFK.S10.U6_1c_removal) (r6 : CriticalFK.S10.P6_1) (r7 : CriticalFK.S08.P5_9)
    (s1 : CriticalFK.S44.Q13_chart) (s2 : CriticalFK.S44.Q13_fresh) (s3 : CriticalFK.S44.Q13_transport)
    (s4 : CriticalFK.S44.CritMap_exists) (s5 : CriticalFK.S44.Q13_trunk) (s6 : CriticalFK.S44.Q13_loops)
    (s7 : CriticalFK.S44.Q13_dense)
    (a1 : CriticalFK.P598.Gap1) (a3 : CriticalFK.P1548.Gap3) (a6 : CriticalFK.K13.Gap6) (a7 : CriticalFK.K13.Gap7) (a8 : CriticalFK.K13.Gap8)
    (c5 : CriticalFK.P1622.TwinEntries) (c6 : CriticalFK.P1622.TwinKernels) (c9 : CriticalFK.P701.Gap9)
    (g1 : CriticalFK.K13.FairCoins) (g2 : CriticalFK.P1868.Gap2) (g3 : CriticalFK.P1868.Gap3) (g4 : CriticalFK.P1868.Gap4)
    (g5 : CriticalFK.P1868.Gap5) (g6 : CriticalFK.P1868.Gap6) (g7 : CriticalFK.P1899.StandardSlices) (g8 : CriticalFK.P1868.Gap8) :
    CriticalFK.P557.Gap4 :=
  P1899.catalogue_of hF h2 c9 h4 installed_pools P1868.SharedMixed_of
    (P1899.pooledShells_of hF (P1868.rootPools r1 r2 r3 r4 r5 r6 r7 s1 s2 s3 s4 s5 s6 s7) (P1868.samplePools_plan hF g1 g2 g3 g4 g5 g6 g8) g7)
    (choice_of hF a1 a3 a6 a7 a8) (P599.SharedCharts_plan (P1468.Gap1_of t1 t2) (P1469.Gap2_of t1 t2) (P1470.Gap3_of t1 t2)
      (P1471.Gap4_of t1 t2) (P1472.Gap5_of t1 t2 t3 r3 r7) (P1473.Gap6_of t1 t2 t3 r7)
      (K14.P599Gap8 t1 t2 t3 r3 r7) h6 h7) hs c5 c6

/-- **`I01.P7_23_actual`** from the pieces, with the clause put in. -/
theorem P7_23_of (h2 : CriticalFK.I01.FieldInputMeasurable) (g1 : CriticalFK.P598.Gap1) (g3 : CriticalFK.P1548.Gap3)
    (g5 : CriticalFK.P1550.PatchPools) (g6 : CriticalFK.K13.Gap6) (g7 : CriticalFK.K13.Gap7) (g8 : CriticalFK.K13.Gap8) : CriticalFK.I01.P7_23_actual :=
  P1548.P7_23_of installed_pools h2 g1 g3 g5 g6 g7 g8

/-- **`I01.L8_2_similarity_actual`**: the clause `FromExplored` of P1761 holds for every surface. -/
theorem L8_2_of (e1 : CriticalFK.K13.Explored_of) (e2 : CriticalFK.K13.ColourRead) (h1 : CriticalFK.P1761.GermZeroOne_repaired) (h2 : CriticalFK.P556.Gap2) (h3 : CriticalFK.P556.Gap3)
    (hb : CriticalFK.I01.SurfaceBlockExtractionExists) (hr : CriticalFK.I01.L7_20_readout_actual)
    (hk : CriticalFK.I01.L7_20_kernels_actual) (hp : CriticalFK.I01.L7_20_product_actual)
    (hc : CriticalFK.I01.ChartsFromInput) (hU : CriticalFK.I01.U8_2_conversion_actual)
    (hf : CriticalFK.I01.FieldCompanionExtension) (h9 : CriticalFK.S08.P5_9) : CriticalFK.I01.L8_2_similarity_actual :=
  fun Ω _ x hx hs => P1761.L8_2_repaired_plan h1 h2 h3 hb hr hk hp hc hU hf h9 Ω x hx hs
    (K13.fromExplored_of e1 e2 (show I01.IsSurface .free x from hx) (P589.surface_explored (κ := .free) hx))

end CriticalFK.K20
#print axioms CriticalFK.K20.TwinBalls_of
#print axioms CriticalFK.K20.L7_26_of_twins
#print axioms CriticalFK.K20.P557Gap4_of
#print axioms CriticalFK.K20.P7_23_of
#print axioms CriticalFK.K20.L8_2_of
