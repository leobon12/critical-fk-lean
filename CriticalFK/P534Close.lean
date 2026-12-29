import CriticalFK.P1906Close
import CriticalFK.P1906Likely
import CriticalFK.P1907
import CriticalFK.P1908
import CriticalFK.P1909
import CriticalFK.P1910
import CriticalFK.P1911
import CriticalFK.P1912
import CriticalFK.P1919
import CriticalFK.P1979Final

/-! P534 (K18): the early joint extraction `I01.SpatialArrayExtractionExists`, closed. All pieces of the plan `P1906.SpatialArrayExtractionExistsR_close` are put in with their proofs; the surface of area one with its exploration is `P1979.UnitRealizedSome_final`. -/
namespace CriticalFK.P534

/-- The text `K15.UnitRealizedSome` is the one which P1979 proves (same words, two namespaces; proof of `K15.UnitRealizedSome_iff`). -/
theorem realizedSome_of (h : CriticalFK.P1979.UnitRealizedSome) : CriticalFK.K15.UnitRealizedSome := by
  obtain ⟨Ω, Z, i1, i2, i3, i4, T, Φ, h, h0, κ, J, a, b, c⟩ := h
  exact ⟨Ω, Z, i1, i2, i3, i4, T, Φ, h, h0, κ, J, a, ⟨b.markov, b.sigma, b.palm, b.pairs, b.good, b.moved, b.good', b.draw⟩, c⟩

/-- **The early joint extraction** from named earlier statements. -/
theorem SpatialArrayExtractionExists_of
    (hFanMesh : CriticalFK.S48.FanMesh) (hTreeExists : CriticalFK.S48.TreeExists) (hFanTheorem : CriticalFK.S48.FanTheorem) (hC5_19 : CriticalFK.S09.C5_19)
    (hPrimaryExtractionExists : CriticalFK.I01.PrimaryExtractionExists) (hMosaicLimitsExist : CriticalFK.I01.MosaicLimitsExist)
    (hFiniteFanRealization : CriticalFK.I01.FiniteFanRealization) (hP5_9 : CriticalFK.S08.P5_9) (hLengthAgreement : CriticalFK.S48.LengthAgreement)
    (hCLE4SphereLaw : CriticalFK.S02.CLE4SphereLaw) (hU6_1b : CriticalFK.S10.U6_1b) (hP5_3 : CriticalFK.S44.P5_3) (hTourUnique : CriticalFK.S44.TourUnique)
    (hQ13_fresh : CriticalFK.S44.Q13_fresh) (hQ17_return : CriticalFK.S44.Q17_return) (hQ17_clock : CriticalFK.S44.Q17_clock)
    (hCritMap_exists : CriticalFK.S44.CritMap_exists) (hQ13_dense : CriticalFK.S44.Q13_dense) (hR_coupling : CriticalFK.S44.R_coupling)
    (hR_marked : CriticalFK.S44.R_marked) (hP5_3_mixed : CriticalFK.S44.P5_3_mixed) (hQ13_grid : CriticalFK.S44.Q13_grid)
    (hLabelInput_critical : CriticalFK.S09.LabelInput_critical) (hQ16_source : CriticalFK.S44.Q16_source) (hR_jumpNodes : CriticalFK.S44.R_jumpNodes)
    (hQ13_fork : CriticalFK.S44.Q13_fork) (hR_lists : CriticalFK.S44.R_lists) (hQ13_target : CriticalFK.S44.Q13_target) (hP5_7_line : CriticalFK.S10.P5_7_line)
    (hP5_7a : CriticalFK.S07.P5_7a) (hP6_1 : CriticalFK.S10.P6_1) (hU6_1a_signs : CriticalFK.S43.U6_1a_signs) :
    CriticalFK.I01.SpatialArrayExtractionExists := by
  have k1 : P1906.TreeLaw := P1906.tree_law hFanMesh hTreeExists hFanTheorem
  have k2 : P534.Gap2 := P1907.Gap2_of
  have k3 : H23.Gap3 := P1908.Gap3_of
  have k4 : P534.Gap4 := P1909.Gap4_of
  have k5 : P534.Gap5 := P1910.Gap5_of
  have k6 : H23.Gap6a := P1919.Gap6a_of
  have k7 : H23.Gap6b := P1911.Gap6b_of hC5_19
  have k8 : P534.Gap7 := P1912.Gap7_of hTreeExists hFanTheorem
  have k9 : P1979.UnitRealizedSome := P1979.UnitRealizedSome_final hP5_3 hTourUnique hQ13_fresh hQ17_return hQ17_clock hCritMap_exists hQ13_dense hR_coupling hR_marked
    hP5_3_mixed hQ13_grid hLabelInput_critical hQ16_source hR_jumpNodes hQ13_fork hR_lists hQ13_target hP5_7_line hP5_7a hCLE4SphereLaw hP6_1 hP5_9 hLengthAgreement
    hU6_1a_signs
  have k10 : K15.UnitRealizedSome := realizedSome_of k9
  exact extractionR_iff.1 (P1906.SpatialArrayExtractionExistsR_close k1 k2 k3 k4 k5 k6 k7 k8 hPrimaryExtractionExists hMosaicLimitsExist hFiniteFanRealization hFanMesh
    hP5_9 hLengthAgreement hCLE4SphereLaw hU6_1b hTreeExists hFanTheorem k10)

end CriticalFK.P534
#print axioms CriticalFK.P534.SpatialArrayExtractionExists_of
