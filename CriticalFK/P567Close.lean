import CriticalFK.P545Close
import CriticalFK.H20Plan
import CriticalFK.H20Four
import CriticalFK.P1870
import CriticalFK.P1871
import CriticalFK.P1872
import CriticalFK.P1873
import CriticalFK.P1874Plan
import CriticalFK.P1914
import CriticalFK.P1915
import CriticalFK.P1916
import CriticalFK.P1917
import CriticalFK.P1918
import CriticalFK.P1875
import CriticalFK.P1876
import CriticalFK.P1877Final
import CriticalFK.P1854Final

/-! P567 (K18): Lemma 9.6 (shells), closed: all eight pieces of the plan `H20Plan` with their proofs, pieces 2 and 3 in the repaired form of P1871. The piece `P1948.Gap1`, behind the wall `P545.Wall_of` in piece 6,
is the first hypothesis of `L9_6_shells_actual_of`; in `L9_6_shells_actual_closed` its proof is put in. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.H20

open I01 P567

/-- `H20.L9_6_shells_actual_plan` with the repaired pieces 2 and 3 in place of `P567.Gap2`, `P567.Gap3`, whose formula is false as first stated. The proof is
that of `H20Plan`, word for word. -/
theorem shells_repaired_plan (h1 : CriticalFK.P567.Gap1) (h2 : CriticalFK.P1871.Gap2) (h3 : CriticalFK.P1871.Gap3) (h4 : CriticalFK.P567.Gap4) (h5 : CriticalFK.H20.Gap5)
    (h6 : CriticalFK.H20.Gap6) (h7 : CriticalFK.P567.Gap7) (h8 : CriticalFK.H20.Gap8) (hdens : CriticalFK.I01.L9_5_density_actual)
    (hin : CriticalFK.I01.OrdinaryShortcutInput) (hreal : CriticalFK.I01.OrdinaryProposalRealization_repaired) :
    CriticalFK.I01.L9_6_shells_actual := by
  intro ξ D hD Ω _ _ x hu h0 hfin hgap
  refine ⟨1/4, by norm_num, fun q hq => ?_⟩
  have hx := x.property.1
  obtain ⟨c₁, d, δ, p, -, hcC, hd, hδ, hsize, hp, hp1, hlab⟩ := shortcut_labels_of hdens ξ D hD Ω x hu h0 hfin hgap
  obtain ⟨hE, hpos, hreg⟩ := P570.regular_ae (P570.coverInput_of hin) hD x hfin
  obtain ⟨a, A, ha, haA, hcap⟩ := h6 ξ D hD Ω x (h5 Ω x ξ.val) c₁ d δ p hd hδ hsize hp hp1
  set C : ℝ≥0 := ((x.val.comparison ξ D).C 0).toNNReal with hCdef
  have hc : c₁ < C := by
    rw [← ENNReal.coe_lt_coe, hCdef, ENNReal.coe_toNNReal hfin.ne]; exact hcC
  have hc' : (0:ℝ) < C - c₁ := sub_pos.2 (by exact_mod_cast hc)
  have hC0 : (0:ℝ) < C := lt_of_le_of_lt c₁.coe_nonneg (by exact_mod_cast hc)
  obtain ⟨e, he, he'⟩ := exists_between (lt_min (show 0 < a/16 by positivity) (show 0 < ((C:ℝ) - c₁) * a / (16 * C) by positivity))
  obtain ⟨r, p₂, hr, hp₂, hable⟩ := hcap e he
  obtain ⟨M, z, s, hz, hamp⟩ := h7 Ω x p₂ q hp₂ hq
  obtain ⟨m, B, a', dm, hB, ha', hdm, hH⟩ := h8 ξ D hD Ω x a A e (q/2) r M z s ha haA he
    (he'.le.trans (min_le_left _ _)) (by positivity) hr hz
  obtain ⟨H, hampH⟩ := hamp m
  obtain ⟨L, comp, bin, Reg, M₀, hL, hslot, hregion, hRm, hR, hW⟩ := hH H
  exact shells hx hreal hc hE hpos hreg hr ha he (he'.trans_le (min_le_right _ _)) hB ha' hdm hq hz.2.1
    (fun j v hv => by
      obtain ⟨a1, a2⟩ := hz.2.2.1 j hv
      exact ⟨by linarith, by linarith⟩)
    hampH ((hlab m).mono fun N ⟨G, g1, g2⟩ => ⟨G, g1, fun i hi => hable _ (g2 i hi)⟩) hL hslot hregion hRm hR hW
    (transport_of h1 hx (h3 Ω x.val hx (h2 Ω x.val hx)) (h4 Ω x ξ.val) hL)

end CriticalFK.H20

namespace CriticalFK.P567

/-- **Lemma 9.6 for the actual shells** from `P1948.Gap1` and named earlier statements. -/
theorem L9_6_shells_actual_of
    (g : CriticalFK.P1948.Gap1) (hTreeExists : CriticalFK.S48.TreeExists) (hMosaicLimitsExist : CriticalFK.I01.MosaicLimitsExist) (hP5_9 : CriticalFK.S08.P5_9)
    (hLengthAgreement : CriticalFK.S48.LengthAgreement) (hP8_5_surface : CriticalFK.I01.P8_5_surface) (hCLE4SphereLaw : CriticalFK.S02.CLE4SphereLaw)
    (hFanTheorem : CriticalFK.S48.FanTheorem) (hFanMesh : CriticalFK.S48.FanMesh) (hP5_3 : CriticalFK.S44.P5_3) (hTourUnique : CriticalFK.S44.TourUnique)
    (hQ13_fresh : CriticalFK.S44.Q13_fresh) (hQ17_return : CriticalFK.S44.Q17_return) (hQ17_clock : CriticalFK.S44.Q17_clock) (hQ13_dense : CriticalFK.S44.Q13_dense)
    (hR_coupling : CriticalFK.S44.R_coupling) (hR_marked : CriticalFK.S44.R_marked) (hP5_3_mixed : CriticalFK.S44.P5_3_mixed) (hQ13_grid : CriticalFK.S44.Q13_grid)
    (hLabelInput_critical : CriticalFK.S09.LabelInput_critical) (hQ16_source : CriticalFK.S44.Q16_source) (hU6_1a_signs : CriticalFK.S43.U6_1a_signs)
    (hP6_1 : CriticalFK.S10.P6_1) (hU6_1h : CriticalFK.S10.U6_1h) (hCritMap_exists : CriticalFK.S44.CritMap_exists) (hR_jumpNodes : CriticalFK.S44.R_jumpNodes)
    (hQ13_fork : CriticalFK.S44.Q13_fork) (hR_lists : CriticalFK.S44.R_lists) (hQ13_target : CriticalFK.S44.Q13_target) (hP5_7_line : CriticalFK.S10.P5_7_line)
    (hP5_7a : CriticalFK.S07.P5_7a) (hU6_1a : CriticalFK.S43.U6_1a) (hU6_1c_disk : CriticalFK.S10.U6_1c_disk) (hU6_1c_removal : CriticalFK.S10.U6_1c_removal)
    (hP2_9 : CriticalFK.S01.P2_9) (hWholeWallExhaustion : CriticalFK.I01.WholeWallExhaustion) (hOrdinarySurfaceCompanion : CriticalFK.I01.OrdinarySurfaceCompanion)
    (hP8_7_actual : CriticalFK.I01.P8_7_actual) (hL7_26_actual : CriticalFK.I01.L7_26_actual) (hChartsFromInput : CriticalFK.I01.ChartsFromInput)
    (hE7_2_embedded_actual : CriticalFK.I01.E7_2_embedded_actual) (hL7_20_readout_actual : CriticalFK.I01.L7_20_readout_actual)
    (hSurfaceBlockExtractionExists : CriticalFK.I01.SurfaceBlockExtractionExists) (hFiniteChartCompilation : CriticalFK.I01.FiniteChartCompilation)
    (hU7_11a : CriticalFK.I01.U7_11a) (hT7_24_family_actual : CriticalFK.I01.T7_24_family_actual) (hU8_2_conversion_actual : CriticalFK.I01.U8_2_conversion_actual)
    (hQ13_chart : CriticalFK.S44.Q13_chart) (hQ13_transport : CriticalFK.S44.Q13_transport) (hQ13_trunk : CriticalFK.S44.Q13_trunk)
    (hQ13_loops : CriticalFK.S44.Q13_loops) (hWholePlane : CriticalFK.S43.WholePlane) (hWholePlaneMobius : CriticalFK.S43.WholePlaneMobius)
    (hOrdinaryKernelConversion : CriticalFK.I01.OrdinaryKernelConversion) (hT1_1 : CriticalFK.S02.T1_1)
    (hPrimaryExtractionExists : CriticalFK.I01.PrimaryExtractionExists) (hL7_15_readers : CriticalFK.I01.L7_15_readers)
    (hL7_15_dense_actual : CriticalFK.I01.L7_15_dense_actual) (hU7_4_factorization_actual : CriticalFK.I01.U7_4_factorization_actual)
    (hL7_16_actual : CriticalFK.I01.L7_16_actual) (hCompletionLimitExists : CriticalFK.I01.CompletionLimitExists) (hQ13_meet : CriticalFK.S44.Q13_meet)
    (hQ13_layer : CriticalFK.S44.Q13_layer) (hFieldInputMeasurable : CriticalFK.I01.FieldInputMeasurable) (hU6_1b : CriticalFK.S10.U6_1b)
    (hL9_5_density_actual : CriticalFK.I01.L9_5_density_actual) (hOrdinaryShortcutInput : CriticalFK.I01.OrdinaryShortcutInput)
    (hOrdinaryProposalRealization_repaired : CriticalFK.I01.OrdinaryProposalRealization_repaired) :
    CriticalFK.I01.L9_6_shells_actual := by
  have k1 : P567.Gap1 := P1870.Gap1_of
  have k2 : H18.RealizedExists := P1854.RealizedExists_of hP5_3 hTourUnique hQ13_fresh hQ17_return hQ17_clock hQ13_dense hR_coupling hR_marked hP5_3_mixed hQ13_grid
    hLabelInput_critical hQ16_source hP5_9 hCLE4SphereLaw hU6_1a_signs hP6_1 hLengthAgreement hU6_1h hCritMap_exists hR_jumpNodes hQ13_fork hR_lists hQ13_target hP5_7_line
    hP5_7a
  have k3 : P1871.Gap2 := P1871.Gap2_of hTreeExists hMosaicLimitsExist hP5_9 hLengthAgreement hP8_5_surface hCLE4SphereLaw hFanTheorem hFanMesh k2
  have k4 : P1871.Gap3 := P1872.Gap3_of hU6_1a hU6_1a_signs hCLE4SphereLaw hU6_1c_disk hU6_1c_removal hP6_1 hP5_9 hP2_9 hWholeWallExhaustion
  have k5 : H20.Gap4 := P1873.Gap4_of hCLE4SphereLaw hP5_9 hP6_1 hWholeWallExhaustion hOrdinarySurfaceCompanion hP8_7_actual hL7_26_actual hChartsFromInput
    hE7_2_embedded_actual hL7_20_readout_actual hSurfaceBlockExtractionExists hFiniteChartCompilation hU7_11a
  have k6 : P567.Gap4 := H20.Gap4_iff.1 k5
  have k7 : P1874.Gap1 := P1914.Gap1_of hCLE4SphereLaw hP5_9 hP6_1 hWholeWallExhaustion hOrdinarySurfaceCompanion hT7_24_family_actual hU8_2_conversion_actual
    hP8_7_actual
  have k8 : P1874.Gap2 := P1915.Gap2_of hU6_1a hU6_1a_signs hCLE4SphereLaw hU6_1c_disk hU6_1c_removal hP6_1 hP5_9 hP2_9 hQ13_chart hQ13_fresh hQ13_transport
    hCritMap_exists hQ13_trunk hQ13_loops hQ13_dense hWholeWallExhaustion hTreeExists hFanTheorem hOrdinarySurfaceCompanion hP8_7_actual
  have k9 : P1874.Gap3 := P1916.Gap3_of
  have k10 : P1874.Gap4 := P1917.Gap4_of hCLE4SphereLaw hP5_9 hP6_1 hWholePlane hWholePlaneMobius
  have k11 : P1874.Gap5 := P1918.Gap5_of hOrdinaryKernelConversion hCLE4SphereLaw hP5_9 hP6_1 hWholePlane hWholePlaneMobius
  have k12 : H20.Gap5 := P1874.Gap5_plan k7 k8 k9 k10 k11 hCLE4SphereLaw hP5_9 hP6_1 hWholePlane hWholePlaneMobius
  have k13 : P545.Gap1 := P545.Wall_of g hTreeExists hFanTheorem hT1_1 hP5_9 hChartsFromInput hPrimaryExtractionExists hMosaicLimitsExist hL7_15_readers
    hL7_15_dense_actual hU7_4_factorization_actual hL7_16_actual hCompletionLimitExists hE7_2_embedded_actual hCLE4SphereLaw hP6_1 hU6_1a_signs hR_jumpNodes
    hWholePlaneMobius hP5_3 hQ13_loops hQ13_meet hQ13_dense hQ17_clock hQ13_layer hQ13_chart hQ13_fresh hQ13_transport hCritMap_exists hQ13_trunk
    hSurfaceBlockExtractionExists hFieldInputMeasurable
  have k14 : H20.Gap6 := P1875.Gap6_of k13 hOrdinarySurfaceCompanion hU8_2_conversion_actual hP8_7_actual hP6_1 hU6_1b hU6_1h hCLE4SphereLaw hP5_9 hWholeWallExhaustion
  have k15 : P567.Gap7 := P1876.Gap7_of hCLE4SphereLaw hU6_1b
  have k16 : H20.Gap8 := P1877.Gap8_of
  exact H20.shells_repaired_plan k1 k3 k4 k6 k12 k14 k15 k16 hL9_5_density_actual hOrdinaryShortcutInput hOrdinaryProposalRealization_repaired

/-- The same with the proof of `P1948.Gap1` (`P1999.Gap1_of`) put in: only named earlier statements stay. -/
theorem L9_6_shells_actual_closed
    (hTreeExists : CriticalFK.S48.TreeExists) (hMosaicLimitsExist : CriticalFK.I01.MosaicLimitsExist) (hP5_9 : CriticalFK.S08.P5_9)
    (hLengthAgreement : CriticalFK.S48.LengthAgreement) (hP8_5_surface : CriticalFK.I01.P8_5_surface) (hCLE4SphereLaw : CriticalFK.S02.CLE4SphereLaw)
    (hFanTheorem : CriticalFK.S48.FanTheorem) (hFanMesh : CriticalFK.S48.FanMesh) (hP5_3 : CriticalFK.S44.P5_3) (hTourUnique : CriticalFK.S44.TourUnique)
    (hQ13_fresh : CriticalFK.S44.Q13_fresh) (hQ17_return : CriticalFK.S44.Q17_return) (hQ17_clock : CriticalFK.S44.Q17_clock) (hQ13_dense : CriticalFK.S44.Q13_dense)
    (hR_coupling : CriticalFK.S44.R_coupling) (hR_marked : CriticalFK.S44.R_marked) (hP5_3_mixed : CriticalFK.S44.P5_3_mixed) (hQ13_grid : CriticalFK.S44.Q13_grid)
    (hLabelInput_critical : CriticalFK.S09.LabelInput_critical) (hQ16_source : CriticalFK.S44.Q16_source) (hU6_1a_signs : CriticalFK.S43.U6_1a_signs)
    (hP6_1 : CriticalFK.S10.P6_1) (hU6_1h : CriticalFK.S10.U6_1h) (hCritMap_exists : CriticalFK.S44.CritMap_exists) (hR_jumpNodes : CriticalFK.S44.R_jumpNodes)
    (hQ13_fork : CriticalFK.S44.Q13_fork) (hR_lists : CriticalFK.S44.R_lists) (hQ13_target : CriticalFK.S44.Q13_target) (hP5_7_line : CriticalFK.S10.P5_7_line)
    (hP5_7a : CriticalFK.S07.P5_7a) (hU6_1a : CriticalFK.S43.U6_1a) (hU6_1c_disk : CriticalFK.S10.U6_1c_disk) (hU6_1c_removal : CriticalFK.S10.U6_1c_removal)
    (hP2_9 : CriticalFK.S01.P2_9) (hWholeWallExhaustion : CriticalFK.I01.WholeWallExhaustion) (hOrdinarySurfaceCompanion : CriticalFK.I01.OrdinarySurfaceCompanion)
    (hP8_7_actual : CriticalFK.I01.P8_7_actual) (hL7_26_actual : CriticalFK.I01.L7_26_actual) (hChartsFromInput : CriticalFK.I01.ChartsFromInput)
    (hE7_2_embedded_actual : CriticalFK.I01.E7_2_embedded_actual) (hL7_20_readout_actual : CriticalFK.I01.L7_20_readout_actual)
    (hSurfaceBlockExtractionExists : CriticalFK.I01.SurfaceBlockExtractionExists) (hFiniteChartCompilation : CriticalFK.I01.FiniteChartCompilation)
    (hU7_11a : CriticalFK.I01.U7_11a) (hT7_24_family_actual : CriticalFK.I01.T7_24_family_actual) (hU8_2_conversion_actual : CriticalFK.I01.U8_2_conversion_actual)
    (hQ13_chart : CriticalFK.S44.Q13_chart) (hQ13_transport : CriticalFK.S44.Q13_transport) (hQ13_trunk : CriticalFK.S44.Q13_trunk)
    (hQ13_loops : CriticalFK.S44.Q13_loops) (hWholePlane : CriticalFK.S43.WholePlane) (hWholePlaneMobius : CriticalFK.S43.WholePlaneMobius)
    (hOrdinaryKernelConversion : CriticalFK.I01.OrdinaryKernelConversion) (hT1_1 : CriticalFK.S02.T1_1)
    (hPrimaryExtractionExists : CriticalFK.I01.PrimaryExtractionExists) (hL7_15_readers : CriticalFK.I01.L7_15_readers)
    (hL7_15_dense_actual : CriticalFK.I01.L7_15_dense_actual) (hU7_4_factorization_actual : CriticalFK.I01.U7_4_factorization_actual)
    (hL7_16_actual : CriticalFK.I01.L7_16_actual) (hCompletionLimitExists : CriticalFK.I01.CompletionLimitExists) (hQ13_meet : CriticalFK.S44.Q13_meet)
    (hQ13_layer : CriticalFK.S44.Q13_layer) (hFieldInputMeasurable : CriticalFK.I01.FieldInputMeasurable) (hU6_1b : CriticalFK.S10.U6_1b)
    (hL9_5_density_actual : CriticalFK.I01.L9_5_density_actual) (hOrdinaryShortcutInput : CriticalFK.I01.OrdinaryShortcutInput)
    (hOrdinaryProposalRealization_repaired : CriticalFK.I01.OrdinaryProposalRealization_repaired) :
    CriticalFK.I01.L9_6_shells_actual := by
  exact P567.L9_6_shells_actual_of P1999.Gap1_of hTreeExists hMosaicLimitsExist hP5_9 hLengthAgreement hP8_5_surface hCLE4SphereLaw hFanTheorem hFanMesh hP5_3
    hTourUnique hQ13_fresh hQ17_return hQ17_clock hQ13_dense hR_coupling hR_marked hP5_3_mixed hQ13_grid hLabelInput_critical hQ16_source hU6_1a_signs hP6_1 hU6_1h
    hCritMap_exists hR_jumpNodes hQ13_fork hR_lists hQ13_target hP5_7_line hP5_7a hU6_1a hU6_1c_disk hU6_1c_removal hP2_9 hWholeWallExhaustion hOrdinarySurfaceCompanion
    hP8_7_actual hL7_26_actual hChartsFromInput hE7_2_embedded_actual hL7_20_readout_actual hSurfaceBlockExtractionExists hFiniteChartCompilation hU7_11a
    hT7_24_family_actual hU8_2_conversion_actual hQ13_chart hQ13_transport hQ13_trunk hQ13_loops hWholePlane hWholePlaneMobius hOrdinaryKernelConversion hT1_1
    hPrimaryExtractionExists hL7_15_readers hL7_15_dense_actual hU7_4_factorization_actual hL7_16_actual hCompletionLimitExists hQ13_meet hQ13_layer hFieldInputMeasurable
    hU6_1b hL9_5_density_actual hOrdinaryShortcutInput hOrdinaryProposalRealization_repaired

end CriticalFK.P567
#print axioms CriticalFK.P567.L9_6_shells_actual_of
#print axioms CriticalFK.P567.L9_6_shells_actual_closed
