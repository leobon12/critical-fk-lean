import CriticalFK.I01StatementsMetric

/-! Top-down logical assembly of the actual metric experiment. -/
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal NNReal
namespace CriticalFK.I01

theorem P8_5_of (hidentify : U8_5d) (htransfer : U8_5e) : P8_5 := by
  refine ⟨?_, htransfer.2⟩
  intro Ω _ x hx
  filter_upwards [hidentify Ω x hx] with ω hω
  exact ⟨hω.1, hω.2, htransfer.1 _ _ hω.1⟩

theorem P9_9_of (hgrowth : E9_13_actual) (hrigid : U9_6e_actual) : P9_9 :=
  ⟨hgrowth, hrigid⟩

theorem P10_10_of (hmod : U10_10_contradiction)
    (hdiam : U10_10_diameter_sphere) (hid : U10_10_identification) : P10_10 := by
  intro Ω _ x hx ξ D hD c hc hr
  exact ⟨hmod, hdiam, hid Ω x hx ξ D hD c hc hr⟩

theorem P11_14_of (hex : CommonExtractionExists) (hrig : P9_9)
    (hend : P10_10) (hlaw : JointLawTransfer) : P11_14 := by
  refine ⟨b_pos, ?_⟩
  intro ξ D hD n hn
  obtain ⟨Ω, mΩ, x, s, hs, hindex, hx⟩ := hex b b_pos n hn
  let := mΩ
  obtain ⟨lo, hi, hlo, _, h⟩ := hrig.2 ξ D hD
  obtain ⟨r, c, hr, hlc, _, hxr, hloc⟩ := h Ω x hx
  have hc : 0 < c := lt_of_lt_of_le hlo hlc
  have hweak := hlaw Ω (x.restrict r) hxr ξ D hD c hc
    (hend Ω (x.restrict r) hxr ξ D hD c hc hloc)
  refine ⟨s ∘ r, c, hs.comp hr, hc, ?_⟩
  simpa only [SpatialData.restrict, hindex, Function.comp_apply] using hweak

/-- Exact owner specialization: the common-joint conclusion uses only q.a. -/
theorem P11_14_specializes (h : P11_14) {Ω : Type} [MeasurableSpace Ω]
    (x : SpatialData Ω) (ξ : Ioi (0 : ℝ)) (D : ST2.DGMetric) :
    S22.P11_14 (quantiles x fixedLevels ξ D) := by
  exact h

end CriticalFK.I01
