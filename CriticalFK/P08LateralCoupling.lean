import CriticalFK.P08Disk
import MoT.S04L6A
import LQGMetric.Papers.DG.L2_2B

noncomputable section
open MeasureTheory ProbabilityTheory Set IGBlueprint MoT MoT.Anc
open scoped ENNReal

namespace CriticalFK.P08

abbrev pinnedLaw := gaussField ⊤ (S03F1.pinKer S03F1.kerC S03F1.circ)

theorem pinned_normalized : LQGMetric.IsNormalizedWPGFF id pinnedLaw :=
  (S03F1.gauss_circ_iff measurable_id).1 (S03S2.free_pinned .plane S03F1.circ_pin.1).1

theorem pinned_radial :
    ∃ X : PlaneField → C(ℝ, ℝ), Measurable X ∧
      pinnedLaw.map X = S03F3.radLaw 1 ∧
      AEMeasurable (fun h => h - S03F3.radFld ⊤ (X h)) pinnedLaw ∧
      pinnedLaw.map (fun h => h - S03F3.radFld ⊤ (X h)) = gaussField ⊤ latC ∧
      ∀ᵐ h ∂pinnedLaw, LocallyIntegrable (fun z : ℂ => X h (Real.log ‖z‖)) := by
  obtain ⟨X, hXm, h⟩ := S03F3.radial_plane
  obtain ⟨⟨hj, hlaw⟩, -⟩ := h (S03S2.free_pinned .plane S03F1.circ_pin.1).1
  haveI : IsProbabilityMeasure (S03F3.radLaw 1) := (S03F3.radLaw_spec zero_le_one).1
  have hXlaw := congrArg (Measure.map Prod.fst) hlaw
  have hLlaw := congrArg (Measure.map Prod.snd) hlaw
  rw [AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hj,
    Measure.map_fst_prod, measure_univ, one_smul] at hXlaw
  rw [AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable hj,
    Measure.map_snd_prod, measure_univ, one_smul] at hLlaw
  refine ⟨X, hXm, hXlaw, measurable_snd.aemeasurable.comp_aemeasurable hj,
    hLlaw, ?_⟩
  have hloc := S03F3.radFld_loc.2 zero_le_one
  rw [← hXlaw] at hloc
  exact ae_of_ae_map hXm.aemeasurable hloc

/-- The whole-plane field pinned on the unit circle splits in its interior
into a unit-disk Dirichlet field and an independent harmonic field. -/
theorem pinned_markov :
    ∃ Z R : PlaneField → PlaneField, Measurable Z ∧ Measurable R ∧
      (∀ h, h = R h + Z h) ∧
      LQGMetric.IsZeroBoundaryGFF (ballW 0 1)
        (fun h => restrictField (ballW 0 1) (Z h)) pinnedLaw ∧
      (∀ᵐ h ∂pinnedLaw, ∃ g : ℂ → ℝ,
        InteractingSLE.GFF.IsHarmRep (ballW 0 1)
          (InteractingSLE.GFF.restrictDist (ballW 0 1) (R h)) g) ∧
      ∃ C b : ℝ, 0 < b ∧ ∀ u : ℝ, 0 ≤ u →
        pinnedLaw {h | ∃ g : ℂ → ℝ,
          InteractingSLE.GFF.IsHarmRep (ballW 0 1)
            (InteractingSLE.GFF.restrictDist (ballW 0 1) (R h)) g ∧
          ∃ z ∈ Metric.closedBall 0 (1 / 2 : ℝ), u < |g z|} ≤
            ENNReal.ofReal (C * Real.exp (-b * u ^ 2)) := by
  letI : IsProbabilityMeasure pinnedLaw := inferInstance
  have hG := (S03S2.free_pinned .plane S03F1.circ_pin.1).1
  have h0 : S03F1.circ (points (ballW 0 1)) = 0 := by
    apply measure_eq_zero_iff_ae_notMem.2
    have h := S03F3.norm_circAt 0
    change ∀ᵐ z ∂S03F1.circ, z ∉ Metric.ball 0 1
    simpa only [S03F3.circAt, Real.exp_zero, S03F1.circ] using
      h.mono (fun z hz => show z ∉ Metric.ball 0 1 from by
        rw [Real.exp_zero] at hz
        rw [mem_ball_zero_iff, hz]
        exact lt_irrefl (1 : ℝ))
  obtain ⟨Zs, hZs, -, hi⟩ := S03F2.exists_parts S03F1.circ_pin.1 measurable_id hG
    (V := fun _ : Unit => ballW 0 1) (fun _ => Metric.isBounded_ball)
    (fun _ => h0) (fun i j hij => False.elim (hij (Subsingleton.elim _ _)))
  let Z := Zs ()
  let R : PlaneField → PlaneField := fun h => h - Z h
  have hZm : Measurable Z := (hZs ()).meas
  have hRm : Measurable R := LQGMetric.measurable_distOn_iff.2 fun φ =>
    (LQGMetric.measurable_distOn_apply φ).sub
      ((LQGMetric.measurable_distOn_apply φ).comp hZm)
  have hdec : ∀ h, h = R h + Z h := fun h => (sub_add_cancel h (Z h)).symm
  have hind : IndepFun R Z pinnedLaw := by
    have h := hi.comp (measurable_pi_apply ()) measurable_id
    simpa only [Finset.univ_unique, Finset.sum_singleton, Function.comp_def,
      id_eq, R, Z] using h.symm
  have hzb := (hZs ()).zb
  have hharm := (hZs ()).harm
  have htail := LQGMetric.DG.L22.dg_lemma22_tail pinned_normalized hRm
    (Filter.Eventually.of_forall hdec) hind hzb (isCompact_closedBall 0 (1 / 2 : ℝ))
    (Metric.closedBall_subset_ball (by norm_num : (1 / 2 : ℝ) < 1))
  refine ⟨Z, R, hZm, hRm, hdec, ?_, ?_, ?_⟩
  · simpa only [funext (S03F2.restrictField_eq_restrictTo (ballW 0 1))] using hzb
  · exact hharm
  · obtain ⟨C, b, hb, ht⟩ := htail
    refine ⟨C, b, hb, fun u hu => ?_⟩
    refine (measure_mono ?_).trans (ht u hu)
    rintro h ⟨g, hg, z, hz, huz⟩
    refine ⟨g, hg.1, fun φ => ?_, z, hz, huz⟩
    rw [← S03F2.restrictField_eq_restrictTo, Lib.N25_2.restrictField_eq le_top]
    exact hg.2 φ

end CriticalFK.P08
