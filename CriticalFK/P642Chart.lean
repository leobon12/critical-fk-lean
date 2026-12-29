import CriticalFK.P204ArmSupport
import IGBlueprint.Lib.N46_2FinMeaA
import IGBlueprint.Lib.N81_1FinRsv
import IGBlueprint.Lib.N23_1Postcompose

/-!
# P642, part 2: the law of the complementary arm in every chart

`chart_dil`: two chord charts of the sphere slit along a simple arc differ by a dilation, since an end of the arc has one access.
`arm_law`: so `S10.complementaryArmLaw e` is the image of the chord under any chord chart of the slit sphere.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric IGBlueprint
open scoped ENNReal

namespace CriticalFK.P642

attribute [local instance] IGBlueprint.Lib.CurveBorel.sphMetric IGBlueprint.Lib.CurveBorel.sph_secondCountable
attribute [-instance] curveTopology

section Post
open IGBlueprint.Lib.SphereTopology IGBlueprint.Lib.SphereRiemann IGBlueprint.Lib

/-- `N23_1.extended_postcompose` for the half-plane. -/
theorem half_post {f : SphereMap} {U : Region} (hf : Extended f half U)
    {M : Sph ≃ₜ Sph} (hMh : ∀ z : ℂ, M (pt z) ≠ pole → HoloAt M z) :
    Extended (M ∘ f) half (M '' U) := by
  obtain ⟨⟨hD,hU,hbij,hC,hhol⟩,hcl⟩ := hf
  refine ⟨⟨hD,⟨M.isOpenMap U hU.1,hU.2.image M M.continuous.continuousOn⟩,
    M.injective.injOn.bijOn_image.comp hbij,M.continuous.comp_continuousOn hC,?_⟩,
    M.continuous.comp_continuousOn hcl⟩
  let G := value ∘ M ∘ f ∘ pt
  have hFca {z : ℂ} (hz : pt z ∈ half) : ContinuousAt f (pt z) :=
    hC.continuousAt (hD.1.mem_nhds hz)
  have hGca {z : ℂ} (hz : pt z ∈ half) (hp : M (f (pt z)) ≠ pole) : ContinuousAt G z := by
    have hpt := SectorSeparation.pt_value_of_ne hp
    have hv : ContinuousAt value (M (f (pt z))) := by rw [← hpt]; exact continuousAt_value _
    have hMfc : ContinuousAt ((M : Sph → Sph) ∘ f) (pt z) := M.continuous.continuousAt.comp (hFca hz)
    have hQ : ContinuousAt ((M : Sph → Sph) ∘ f ∘ pt) z := hMfc.comp OnePoint.continuous_coe.continuousAt
    change ContinuousAt (value ∘ ((M : Sph → Sph) ∘ f ∘ pt)) z
    exact ContinuousAt.comp (g := value) (f := (M : Sph → Sph) ∘ f ∘ pt) hv hQ
  have hGd {z : ℂ} (hz : pt z ∈ half) (hp : f (pt z) ≠ pole)
      (hq : M (f (pt z)) ≠ pole) : DifferentiableAt ℂ G z := by
    have hpt := SectorSeparation.pt_value_of_ne hp
    exact HoloAt.comp (hhol z hz hp) (hFca hz) hpt.symm (hMh _ (hpt.symm ▸ hq))
  intro z hz hp
  change DifferentiableAt ℂ G z
  by_cases he : f (pt z) = pole
  · have hc := M.continuous.continuousAt.comp (hFca hz)
    have hc' : ContinuousAt ((M : Sph → Sph) ∘ f ∘ pt) z := hc.comp OnePoint.continuous_coe.continuousAt
    have hn : ∀ᶠ u in 𝓝 z, M (f (pt u)) ≠ pole :=
      hc'.preimage_mem_nhds (isOpen_ne.mem_nhds hp)
    have hD' : ∀ᶠ u in 𝓝 z, pt u ∈ half :=
      OnePoint.continuous_coe.continuousAt.preimage_mem_nhds (hD.1.mem_nhds hz)
    apply (Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt _
      (hGca hz hp)).differentiableAt
    filter_upwards [mem_nhdsWithin_of_mem_nhds hn,mem_nhdsWithin_of_mem_nhds hD',
      self_mem_nhdsWithin] with u hu huD hne
    apply hGd huD _ hu
    intro h
    exact hne (OnePoint.coe_injective (hbij.injOn huD hz (h.trans he.symm)))
  · exact hGd hz he hp

end Post

open IGBlueprint.Lib

/-- A conformal map of the sphere which moves `x` to `∞`. -/
theorem exists_move (x : Sph) : ∃ M : Sph ≃ₜ Sph, M x = pole ∧ ∀ z : ℂ, M (pt z) ≠ pole → SphereRiemann.HoloAt M z := by
  cases x using OnePoint.rec with
  | infty => exact ⟨Homeomorph.refl _, rfl, fun z _ => differentiableAt_id⟩
  | coe o =>
    refine ⟨SphereTopology.toPole o, SphereTopology.toPole_self o, fun z hz => ?_⟩
    have hz0 : z - o ≠ 0 := fun h => hz (by rw [SphereTopology.toPole_apply_pt, h]; exact SphereTopology.toPole_self o ▸ by rw [SphereTopology.toPole_apply_pt, sub_self])
    have hd : DifferentiableAt ℂ (fun w : ℂ => (w - o)⁻¹) z := (differentiableAt_id.sub_const o).inv hz0
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [(continuous_id.sub continuous_const).continuousAt.eventually_ne hz0] with w hw
    show value (SphereTopology.toPole o (pt w)) = _
    rw [SphereTopology.toPole_apply_pt, SphereTopology.invert_pt_of_ne (show w - o ≠ 0 from hw)]
    rfl

/-- Two chord charts of the sphere slit along a simple arc differ by a dilation. -/
theorem chart_dil {e : Curve} (he : e.Simple) {f g : SphereMap} (hf : ChordChart f e.traceᶜ e.finish e.start)
    (hg : ChordChart g e.traceᶜ e.finish e.start) :
    ∃ a : ℝ, 0 < a ∧ EqOn f (g ∘ N17_2Chart.aff a 0) (closure half) := by
  have hinj := N7_1C.injective_rep he
  have ht : range e.rep = e.trace := (N7_1C.trace_eq_range e).symm
  have e0 : e.rep 0 = e.start := (N17_2Chart.run_coe e 0).symm
  have e1 : e.rep 1 = e.finish := (N17_2Chart.run_coe e 1).symm
  have hg' : Extended g half (range e.rep)ᶜ := by rw [ht]; exact hg.1
  have h0 : ∀ p ∈ closure half, g p = e.finish → p = pt 0 := fun p hp h =>
    N46_2Fin.ends hinj hg' (N46_2Fin.connected_last hinj) hp N17_2Chart.pt_zero_mem (h.trans e1.symm) (hg.2.1.trans e1.symm)
  have h1 : ∀ p ∈ closure half, g p = e.start → p = pole := fun p hp h =>
    N46_2Fin.ends hinj hg' (N46_2Fin.connected_first hinj) hp N17_2Chart.pole_mem (h.trans e0.symm) (hg.2.2.trans e0.symm)
  obtain ⟨M, hM, hMh⟩ := exists_move e.start
  have hp : pole ∉ M '' e.traceᶜ := by
    rintro ⟨x, hx, h⟩
    exact hx (M.injective (h.trans hM.symm) ▸ ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩)
  have mk : ∀ {k : SphereMap}, ChordChart k e.traceᶜ e.finish e.start → ChordChart (M ∘ k) (M '' e.traceᶜ) (M e.finish) (M e.start) :=
    fun h => ⟨half_post h.1 hMh, congrArg M h.2.1, congrArg M h.2.2⟩
  obtain ⟨a, ha, h⟩ := N13_1Fin.chord_unique hp (mk hf) (mk hg) (fun p hp h => h0 p hp (M.injective h)) fun p hp h => h1 p hp (M.injective h)
  exact ⟨a, ha, fun p hp => M.injective (h hp)⟩

theorem aff_dilation (a : ℝ) : N17_2Chart.aff a 0 = dilation a := (N17_2Chart.dilation_eq a).symm

/-- **The law of the complementary arm, in every chart.** -/
theorem arm_law {e : Curve} (he : e.Simple) {f : SphereMap} (hf : ChordChart f e.traceᶜ e.finish e.start) :
    S10.complementaryArmLaw e = (chordal 4 (Word.adjacent 0 0)).map fun c => c.map f := by
  have h4 : (0 : ℝ) < 4 := by norm_num
  have hw := N6_3.ordered_adjacent 0 0
  have hs := P204.slitChart_spec_of_simple he
  have hm := N14_1.aemeasurable_map_chordal h4 hw hs.1.2
  have e1 : S10.complementaryArmLaw e = (chordal 4 (Word.adjacent 0 0)).map fun c => c.map (S10.slitChart e) := by
    have hm' : AEMeasurable (fun c : Curve => c.map (S10.slitChart e)) ((paired 4 (Word.adjacent 0 0)).map Prod.fst) := by
      rwa [N4_5ZT.paired_fst h4 hw]
    rw [← N4_5ZT.paired_fst h4 hw, AEMeasurable.map_map_of_aemeasurable hm' measurable_fst.aemeasurable]
    rfl
  obtain ⟨a, ha, h⟩ := chart_dil he hf hs
  have hd := Root811.Piece.adj_scale h4 0 0 ha
  have hD : Continuous (dilation a) := by
    rw [← aff_dilation]; exact N17_2Chart.continuous_aff ha 0
  have hDm : MapsTo (dilation a) (closure half) (closure half) := by
    rw [← aff_dilation]; exact N17_2Chart.mapsTo_aff ha 0
  have hDc := (N17_2Chart.continuous_mapCurve hD).measurable
  rw [e1]
  conv_lhs => rw [← hd]
  rw [AEMeasurable.map_map_of_aemeasurable (by rwa [hd]) hDc.aemeasurable]
  refine Measure.map_congr ((N3_2.ae_trace h4 hw).mono fun c hc => ?_)
  show (c.map (dilation a)).map (S10.slitChart e) = c.map f
  have hK := isClosed_closure (s := (half : Set Sph)) |>.isCompact
  rw [N17_2Chart.map_map hK hK hc hD.continuousOn hDm hs.1.2, ← aff_dilation]
  exact N17_2Chart.map_congr hc fun p hp => (h hp).symm

end CriticalFK.P642
