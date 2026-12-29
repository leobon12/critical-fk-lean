import CriticalFK.P03NormalizedSphere
import CriticalFK.P46FixedComparison
import CriticalFK.P46PlanarCharts

/-! Identification of the completed metric with the coherent L2.10 chart versions. -/
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open scoped ENNReal Classical
namespace CriticalFK.P03
open ST2 S02

theorem regular_internal_subwindow (ξ : Ioi (0 : ℝ)) (D : DGMetric)
    (H : HMinusOne) (c : SphereDistance) (hc : ExtendsRegular ξ D H c)
    (V : Window) (hV : V ≤ S01.sampledPlaneWindow) (x y : V) :
    ST2.internalDistance c (pt '' (V : Set ℂ)) (pt x) (pt y) =
      P02.internalDistance (localMetric ξ D S01.sampledPlaneWindow
        (restrictField S01.sampledPlaneWindow (localField 2 H)))
        {z | z.1 ∈ (V : Set ℂ)} ⟨x, hV x.2⟩ ⟨y, hV y.2⟩ := by
  have he : (fun z : S01.sampledPlaneWindow => pt (z : ℂ)) ''
      {z | z.1 ∈ (V : Set ℂ)} = pt '' (V : Set ℂ) := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨w, hw, rfl⟩
    · rintro ⟨w, hw, rfl⟩
      exact ⟨⟨w, hV hw⟩, hw, rfl⟩
  rw [← he]
  exact chart_internalDistance _ c _ regular_pt_embedding hc.2
    {z | z.1 ∈ (V : Set ℂ)} ⟨x, hV x.2⟩ ⟨y, hV y.2⟩

theorem ae_regular_internal_subwindow
    (h9 : S01.P2_9) (h10 : S02.L2_10)
    (ξ : Ioi (0 : ℝ)) (D : DGMetric) (hD : IsCriticalDG ξ D)
    (M : HMinusOne → SphereDistance)
    (hM : ∀ᵐ s ∂(Pcrit : Measure State), ExtendsRegular ξ D s.1 (M s.1))
    (V : Window) (hV : V ≤ S01.sampledPlaneWindow) :
    ∀ᵐ s ∂(Pcrit : Measure State), ∀ x y : V,
      ST2.internalDistance (M s.1) (pt '' (V : Set ℂ)) (pt x) (pt y) =
        localMetric ξ D V (restrictField V (localField 2 s.1)) (x, y) := by
  have hR := (h10.2 ξ D hD).1.restriction (Pcrit : Measure State)
    S01.sampledPlaneWindow V hV _ (P46.sampledPlane_locallyAC h10 h9)
  filter_upwards [hM, hR] with s hs hr x y
  rw [regular_internal_subwindow ξ D s.1 (M s.1) hs V hV x y]
  simpa only [P02.restrictField_restrict hV le_top] using hr x y

theorem planeMap_regular_conf (f : Sphere ≃ₜ Sphere) (hf : IsMobius f)
    (U : Window) (hU : (f ∘ pt) '' (U : Set ℂ) ⊆ ST2.punctured) :
    MoT.Conf (P46.planeMap f) U S01.sampledPlaneWindow ∧
      ∀ z ∈ (U : Set ℂ), pt (P46.planeMap f z) = f (pt z) := by
  have hm : MapsTo (f ∘ pt) (U : Set ℂ) (pt '' (S01.sampledPlaneWindow : Set ℂ)) := by
    intro z hz
    obtain ⟨w, hw⟩ := regular_chart_surjective ⟨f (pt z), hU ⟨z, hz, rfl⟩⟩
    exact ⟨w, w.2, hw⟩
  refine ⟨P46.planeMap_conf f hf hm, ?_⟩
  intro z hz
  obtain ⟨w, hw, he⟩ := hm hz
  change pt w = f (pt z) at he
  exact P46.planeMap_pt f (by rw [← he]; exact OnePoint.coe_ne_infty w)

theorem ae_completion_local_charts
    (h9 : S01.P2_9) (h10 : S02.L2_10) (h14 : S02.P2_14)
    (ξ : Ioi (0 : ℝ)) (D : DGMetric) (hD : IsCriticalDG ξ D)
    (M : HMinusOne → SphereDistance)
    (hM : ∀ᵐ s ∂(Pcrit : Measure State), ExtendsRegular ξ D s.1 (M s.1))
    (f : Sphere ≃ₜ Sphere) (hf : IsMobius f) (U : Window)
    (hU : (f ∘ pt) '' (U : Set ℂ) ⊆ ST2.punctured) :
    ∀ᵐ s ∂(Pcrit : Measure State), ∀ u v : U,
      ST2.internalDistance (M s.1) ((f ∘ pt) '' (U : Set ℂ)) (f (pt u)) (f (pt v)) =
        localMetric ξ D U (restrictField U (localField 2 (recoordinate 2 s.1 f))) (u, v) := by
  obtain ⟨hψ, he⟩ := planeMap_regular_conf f hf U hU
  let V := P46.chartImage hψ
  have hV : V ≤ S01.sampledPlaneWindow := image_subset_iff.mpr hψ.maps
  have honto := P46.confOnto_chartImage hψ
  have hconf : SupercriticalConformalCovariance.IsConformalBijection (P46.planeMap f) U V :=
    ⟨honto.1, honto.2⟩
  have hac := P46.locallyAC_restrict (Pcrit : Measure State) _
    (P46.sampledPlane_locallyAC h10 h9) hV
  have hac' : P02.LocallyAC V (Pcrit : Measure State)
      (fun s => restrictField V (localField 2 s.1)) := by
    simpa only [P02.restrictField_restrict hV le_top] using hac
  have hcov := h14 ξ D hD U V (P46.planeMap f) hconf
    (Pcrit : Measure State) _ hac'
  have hset : pt '' (V : Set ℂ) = (f ∘ pt) '' (U : Set ℂ) := by
    change pt '' (P46.planeMap f '' (U : Set ℂ)) = _
    rw [image_image]
    exact image_congr he
  have hfield (H : HMinusOne) : restrictField U (localField 2 (recoordinate 2 H f)) =
      SupercriticalConformalCovariance.confPullbackField 2 hconf
        (restrictField V (localField 2 H)) := by
    rw [P02.confPullbackField_eq_chg]
    exact P46.recoordinate_chg H f hf honto.conf (fun z hz => (he z hz).symm)
  filter_upwards [ae_regular_internal_subwindow h9 h10 ξ D hD M hM V hV, hcov]
    with s hs hc u v
  rw [hfield, hc u v, ← hset, ← he u u.2, ← he v v.2]
  exact hs ⟨P46.planeMap f u, honto.conf.maps u.2⟩
    ⟨P46.planeMap f v, honto.conf.maps v.2⟩

end CriticalFK.P03
