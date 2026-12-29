import CriticalFK.P11CircleMeasure
import CriticalFK.P11CircleMap
import MoT.GENA

noncomputable section
open Set MeasureTheory Filter Topology Metric QuantumZipper IGBlueprint MoT MoT.Anc
open scoped ENNReal Classical
namespace CriticalFK.P11
open IGBlueprint.Lib IGBlueprint.Lib.N76_1Fin

attribute [local irreducible] chg pullAdd regular restrictField quantumCircle

theorem chg_add_correction {γ : ℝ} {U V : Window} {F : ℂ → ℂ}
    (hF : Conf F V U) (h : Fld U) {u : ℂ → ℝ} (hu : ContinuousOn u (points U)) :
    chg γ V F (h + regular U u) =
      pullAdd V F (fun z => u (F z) + quantumQ γ * Real.log ‖deriv F z‖) h := by
  have hb := corr_cont hF.diff hF.inj (hu.mono (mapsTo_iff_image_subset.1 hF.maps)) (quantumQ γ)
  ext φ
  obtain ⟨ψ, h1, h2, h3⟩ := MoT.Pf.S23_I1r.pairing hF.diff hF.inj hF.maps
    (hF.corr_cont γ) hb φ
  unfold chg
  change pullAdd V F (corr γ F) (h + regular U u) φ = _
  rw [h1, h2]
  change h ψ + regular U u ψ + _ = _
  rw [S03S2.reg_apply (S03S2.loc_cont hu), h3 u]
  have hi1 := S03S2.int_test (S03S2.loc_cont (hu.comp hF.diff.continuousOn hF.maps)) φ
  have hi2 := S03S2.int_test (S03S2.loc_cont (hF.corr_cont γ)) φ
  change Integrable (fun z => u (F z) * φ z) volume at hi1
  rw [add_assoc, ← integral_add hi1 hi2]
  congr 1
  apply integral_congr_ae
  apply ae_of_all
  intro z
  change u (F z) * φ z + corr γ F z * φ z =
    (u (F z) + quantumQ γ * Real.log ‖deriv F z‖) * φ z
  simp only [corr, Q, Qc, quantumQ]
  ring

theorem loc_of_dom_ball {z : ℂ} {r : ℝ} {μ : Measure (Fld (ballW z r))}
    (hμ : DomGFF (ballW z r) μ) : LocGFF (ballW z r) μ := by
  apply S03S2.locGFF_of
  intro w hw
  obtain ⟨s, hs, hsub⟩ := Metric.mem_nhds_iff.1 ((ballW z r).isOpen.mem_nhds hw)
  have hsub' : closedBall w (s / 2) ⊆ points (ballW z r) :=
    (closedBall_subset_ball (by linarith)).trans hsub
  exact ⟨s / 2, half_pos hs, hsub', S03S2A.dom_ball hμ (ball_subset_closedBall.trans hsub')⟩

theorem gffLaw_dom_ball (z : ℂ) (r : ℝ) : DomGFF (ballW z r) (gffLaw (ballW z r) 0) := by
  have hG := Lib.N25_2.gff_gffLaw (LQGMetric.zbAdmissible_of_isBounded (isBounded_ball (x := z) (r := r)))
    (S03S2.zero_loc (ballW z r))
  refine ⟨Fld (ballW z r), inferInstance, gffLaw (ballW z r) 0, id, fun _ _ => 0,
    hG, fun _ => continuousOn_const, ?_, ?_⟩
  · simpa only [regular_zero, add_zero] using measurable_id.aemeasurable
  · simpa only [regular_zero, add_zero, Measure.map_id] using
      (Measure.AbsolutelyContinuous.rfl : gffLaw (ballW z r) 0 ≪ gffLaw (ballW z r) 0)

/-- One event for every conformal chart and every continuous correction of
a zero-boundary field on a disk. -/
theorem gff_ball_circleRule {γ : ℝ} (hγ : γ ∈ Ioo 0 2) (z : ℂ) (r : ℝ) :
    ∀ᵐ h ∂gffLaw (ballW z r) 0, CircleRule γ (ballW z r) h := by
  let U := ballW z r
  have hloc := loc_of_dom_ball (gffLaw_dom_ball z r)
  filter_upwards [step_chart U (isBounded_ball (x := z) (r := r)),
    (n76_1 γ hγ).2.1 U U.isOpen (isBounded_ball (x := z) (r := r)),
    S03A2.area_class hγ U (gffLaw U 0) hloc, GEN.area_rule hγ hloc] with h hh hfull harea hrule
  intro u hu V F hF g hg
  have he := chg_add_correction (γ := γ) hF h hu
  have hg' := hg.trans he
  have hb := corr_cont hF.diff hF.inj (hu.mono (mapsTo_iff_image_subset.1 hF.maps)) (quantumQ γ)
  have hfull' := hfull.2.2.2 V F u hF.diff hF.inj (mapsTo_iff_image_subset.1 hF.maps) hu
  have hA : AreaLimit γ (chg γ V F (h + regular U u))
      (areaLimit γ (chg γ V F (h + regular U u))) := by rw [he]; exact hfull'.2.1
  have hmap : (areaLimit γ (chg γ V F (h + regular U u))).map F =
      (weight (areaLimit γ h) (fun w => Real.exp (γ * u w))).restrict (F '' points V) := by
    rw [he]
    exact hfull'.2.2.2
  have hq := chart_areaLimit_eq hrule harea.self.circles hu hF hA hmap
  refine ⟨fun K hK hKV => chart_circle_continuous hh hF.diff hF.inj hF.maps hb hg' hK hKV, ?_⟩
  apply chart_circle_area hh hF.diff hF.inj hF.maps hb hg'
  rw [hg, hq]
  exact hA

theorem dom_ball_circleRule {γ : ℝ} (hγ : γ ∈ Ioo 0 2) {z : ℂ} {r : ℝ}
    {μ : Measure (Fld (ballW z r))} (hμ : DomGFF (ballW z r) μ) :
    ∀ᵐ h ∂μ, CircleRule γ (ballW z r) h := by
  let B := ballW z r
  have : LocallyCompactSpace (points B) := B.isOpen.locallyCompactSpace
  apply S03A2.dom_event (E := id) (Good := CircleRule γ B) (A := points B) B.isOpen.measurableSet subset_rfl subset_closure
    measurable_id (fun h u hu hh => circleRule_add hh hu) _ (S03S2.domGFF_iff.1 hμ)
  intro Ω _ P Z hZ
  have hz := (S03S2.gff_iff_zb.1 hZ).2
  have he := Lib.N25_2.map_eq_gffLaw_zero
    (LQGMetric.zbAdmissible_of_isBounded (isBounded_ball (x := z) (r := r))) hz
  have h := gff_ball_circleRule hγ z r
  change ∀ᵐ h ∂gffLaw B (fun _ => 0), CircleRule γ B h at h
  rw [← he] at h
  exact ae_of_ae_map hz.measurable.aemeasurable h

end CriticalFK.P11
