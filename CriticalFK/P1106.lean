import CriticalFK.P1002Plan
import CriticalFK.P1001Charts
import CriticalFK.P1000Support

/-! P1106: the conditional loop law survives normalization and area marking.
The canonical dilation of a field is undone on the auxiliary field, whose law
is invariant; the mark `z` of the normalized disk becomes `a z`. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint MoT
open scoped ENNReal Classical
namespace CriticalFK.P1106
open S49 ST3 P719

/-- The chart of a dilated mark is the dilated chart. -/
theorem rootChart_scale {a : ℝ} (ha : 0 < a) {z : ℂ} (hz : z ∈ H)
    (hz' : (a : ℂ) * z ∈ H) {u : Sph} (hu : u ∈ disc) :
    dilation a (P612.rootChart z hz u) = P612.rootChart ((a : ℂ) * z) hz' u := by
  obtain ⟨w, hw, rfl⟩ := hu
  have h1 : ‖w‖ < 1 := mem_ball_zero_iff.1 hw
  rw [P612.rootChart_pt hz h1, P612.rootChart_pt hz' h1, P609.dil_pt, P607.rootH_scale ha]

/-- The loops of the dilated surface seen from `z` are the loops seen from `a z`. -/
theorem pull_dil {R : Reader} (hR : Reads R) {x : S44.Duo} (hx : P1000.Geometry R x)
    {a : ℝ} (ha : 0 < a) {z : ℂ} (hz : z ∈ H) :
    pull z (R.disk (P467.dd a x)) = pull ((a : ℂ) * z) (R.disk x) := by
  have hz' := P609.mul_H ha hz
  have hd := P1000.geometry_dil hR x a ha hx
  refine P612.loopsBy_unique (P612.rootChart _ hz').injective.injOn ?_
    (P612.pull_spec hz' hx.1 hx.2)
  obtain ⟨e, he⟩ := P612.pull_spec hz hd.1 hd.2
  obtain ⟨f, hf⟩ := (hR.dil x a ha).1
  refine ⟨(e.trans (Equiv.subtypeUnivEquiv fun _ => subset_univ _)).trans f,
    fun i => ⟨(he i).1, (he i).2.1, ?_⟩⟩
  refine ((hf (e i).1).2.2.trans (congrArg (fun S => dilation a '' S) (he i).2.2)).trans ?_
  rw [image_image]
  exact image_congr fun u hu => rootChart_scale ha hz hz' ((he i).2.1 hu)

theorem Gap1_of : CriticalFK.P1002.Gap1 := by
  intro R hR V hV F mF
  have hg := P1000.geometry_root hR
  have hlaw : S44.duoLaw = S41.D2.prod (S41.heights 0 0).law := by
    rw [P467.const_law]
    rfl
  rw [hlaw] at hg
  filter_upwards [P1002.loop_fibers hR, Measure.ae_ae_of_ae_prod hg, P610.ae_GF,
    P467.ae_G2] with h hl hs hf h2
  have ha := P467.md_pos h2
  have hn := P467.nrm_eq h2
  have hfin : S41.area 2 (P467.nrm h) univ < ⊤ := by
    rw [hn]
    exact ((P610.dl_GF ha).2 hf).2.2
  generalize P467.md h = a at ha hn
  let N := P467.nrm h
  let T : HField × ℂ → ℝ≥0∞ := fun p =>
    F (P1001.fieldView (N, p.2), P1001.chartLoops ((a : ℂ) * p.2, R.disk (h, p.1)))
  have mT : Measurable T := mF.comp
    ((P1001.measurable_fieldView.comp (measurable_const.prodMk measurable_snd)).prodMk
      (P1001.measurable_chartLoops.comp ((measurable_snd.const_mul _).prodMk
        (hR.meas.1.comp (measurable_const.prodMk measurable_fst)))))
  have mL : Measurable (fun ψ : HField => P610.areaMean (fun p => F (V p)) (N, ψ)) :=
    (P610.measurable_areaMean (mF.comp hV.measurable)).comp
      (measurable_const.prodMk measurable_id)
  calc
    _ = ∫⁻ ψ, P610.areaMean (fun p => F (V p)) (N, ψ)
        ∂(S41.heights 0 0).law.map (P467.dp a) := by rw [P467.const_dp 0 ha]
    _ = ∫⁻ ψ, P610.areaMean (fun p => F (V p)) (N, P467.dp a ψ)
        ∂(S41.heights 0 0).law := lintegral_map mL (P467.measurable_dpa ha)
    _ = ∫⁻ ψ, ∫⁻ z, T (ψ, z) ∂(P607.halfAM N : Measure ℂ) ∂(S41.heights 0 0).law := by
      apply lintegral_congr_ae
      filter_upwards [hs] with ψ hψ
      dsimp only [P610.areaMean]
      rw [← P1001.halfAM_eq hfin]
      apply lintegral_congr_ae
      filter_upwards [P607.halfAM_inside N] with z hz
      have hz' := P609.mul_H ha hz
      have he : (N, P467.dp a ψ) = P467.dd a (h, ψ) := Prod.ext hn rfl
      have hd := P1000.geometry_dil hR (h, ψ) a ha hψ
      dsimp only [T, P1001.chartLoops]
      rw [he, hV.good (P467.dd a (h, ψ), z) hz hd.1 hd.2, P1001.fieldView_eq _ hz,
        P1001.chart_eq hz', ← P609.pull_eq hz' hψ.1 hψ.2, ← pull_dil hR hψ ha hz]
      dsimp only [view, discView]
      rw [← he]
    _ = ∫⁻ z, ∫⁻ ψ, T (ψ, z) ∂(S41.heights 0 0).law ∂(P607.halfAM N : Measure ℂ) :=
      lintegral_lintegral_swap mT.aemeasurable
    _ = ∫⁻ z, ∫⁻ Γ, F (P1001.fieldView (N, z), Γ) ∂nest ∂(P607.halfAM N : Measure ℂ) := by
      apply lintegral_congr_ae
      filter_upwards [P607.halfAM_inside N] with z hz
      have hz' := P609.mul_H ha hz
      have mG : Measurable (fun Γ : LoopCollection => F (P1001.fieldView (N, z), Γ)) :=
        mF.comp (measurable_const.prodMk measurable_id)
      have mD : Measurable (fun ψ : HField =>
          mapCollection (P612.diskChart ((a : ℂ) * z) hz') (R.disk (h, ψ))) :=
        (mapCollection_continuous _).measurable.comp
          (hR.meas.1.comp (measurable_const.prodMk measurable_id))
      rw [← hl _ hz', lintegral_map mG mD]
      dsimp only [T, P1001.chartLoops]
      rw [P1001.chart_eq hz']
    _ = _ := rfl

end CriticalFK.P1106
#print axioms CriticalFK.P1106.Gap1_of
