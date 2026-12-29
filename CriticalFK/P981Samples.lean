import CriticalFK.P981Clock

/-! Clock convergence on the original samples, also for the redirected target. -/
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint
open scoped NNReal ENNReal Classical
namespace CriticalFK.P981
open S05 S07 P933

theorem signed_control (htr : S44.Q13_transport) (h : S44.P5_3)
    {z : Split} (hz : z ∈ F04.positiveQuadrant) (c : ℝ) :
    ∀ᵐ w ∂signedInputLaw z c, ClockControl w.1 (inputGeometry c w) := by
  have hζ := P474.finite_positive_lifetime h hz
  rw [← (htr.2.2 z hz c).2] at hζ
  have hζ' := ae_of_ae_map (htr.2.2 z hz c).1 hζ
  filter_upwards [P474.signed_good htr h hz c, hζ'] with w hw hζw
  have hm : MatchedJumps (cutReadout 2 (w.1, inputGeometry c w)) :=
    hw.2.2.2.2.2.2.1
  have hi : IntrinsicClock (branchPath (cutReadout 2 (w.1, inputGeometry c w))) :=
    hw.2.2.2.2.2.2.2
  exact control_of _ _ hm hi (P474.late_of_intrinsic hw.1 hw.2.1 hm hi
    hζw.1 hζw.2 hw.2.2.2.2.1)

theorem redirect_control (htr : S44.Q13_transport) (h : S44.P5_3)
    {z : Split} (hz : z ∈ F04.positiveQuadrant) (c : ℝ)
    (a : S07.Side) (u : ℝ) (hu : 0 < u) (huz : u < coordinate a z) :
    ∀ᵐ w ∂signedInputLaw z c,
      ClockControl (redirectDisk z a u w) (redirectGeometry z c a u w) := by
  let v := S44.sideLabel z a u
  have hv : v ∈ Ioo (0 : ℝ) 1 := sideLabel_mem hz hu huz
  have hs := add_pos hz.1 hz.2
  have hz' : ((z.1 + z.2) * v, (z.1 + z.2) * (1 - v)) ∈ F04.positiveQuadrant :=
    ⟨mul_pos hs hv.1, mul_pos hs (sub_pos.2 hv.2)⟩
  have H := signed_control htr h hz' c
  rw [← P474.remark_split hz c v] at H
  exact ae_of_ae_map (P474.measurable_remark v).aemeasurable H

end CriticalFK.P981
