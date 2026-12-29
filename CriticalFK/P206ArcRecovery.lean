import CriticalFK.P206RemainderRigidity
import CriticalFK.P206ConditionalRigidity
import CriticalFK.P206SlitFullKernel

/-! A Borel real remainder read from the observed arc and its quotient.
The parent loop is not part of the decoding record. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
namespace CriticalFK.P206
open S10 Lib

theorem measurable_field_sub_map {G : PlaneField → PlaneField} (hG : Measurable G) :
    Measurable (fun h : PlaneField => h - G h) := by
  apply LQGMetric.measurable_distOn_iff.mpr
  intro φ
  exact (LQGMetric.measurable_distOn_apply φ).sub
    ((LQGMetric.measurable_distOn_apply φ).comp hG)

/-- The actual single-arc Gaussian prescription fixes the absolute phase
of a remainder whose removed field vanishes in an open arc collar. -/
theorem arc_remainder_recovers (hB : S10.U6_1b) (hL : S10.L6_2_initial)
    (p : Bool) (B : Window) (hball : CoordinateBall B)
    (O : Window) (E : Set ArcData) (hE : MeasurableSet E)
    (hEO : ∀ a ∈ E, a.arc.trace ⊆ onSphere O)
    (G : PlaneField → PlaneField) (hG : Measurable G)
    (hzero : ∀ᵐ x ∂(arcCampbell p B).restrict (Prod.snd ⁻¹' E),
      restrictField O (G (liftAtWall x.1.1.1 x.1.2)) = 0) :
    Recovers ((arcCampbell p B).restrict (Prod.snd ⁻¹' E))
      (fun x => (x.2, reduceField commonPeriod
        (liftAtWall x.1.1.1 x.1.2 - G (liftAtWall x.1.1.1 x.1.2))))
      (fun x => liftAtWall x.1.1.1 x.1.2 - G (liftAtWall x.1.1.1 x.1.2)) := by
  let := auxiliary_standardBorel
  let := arc_standardBorel
  let := LQGMetric.standardBorelSpace_distOn (⊤ : Window)
  let : SigmaFinite ((arcCampbell p B).map Prod.snd) :=
    (hL p B hball).2.2.2.2.2.2.2.2.2.2.2
  let M := (arcCampbell p B).restrict (Prod.snd ⁻¹' E)
  let H := fun x : ArcSample => liftAtWall x.1.1.1 x.1.2
  let F := fun h : PlaneField => h - G h
  have hF : Measurable F := measurable_field_sub_map hG
  have hH : AEMeasurable H M := (P205.arc_lift_aem hB p B).restrict
  have hν : M.map Prod.snd = ((arcCampbell p B).map Prod.snd).restrict E :=
    (Measure.restrict_map measurable_snd hE).symm
  let : SigmaFinite (M.map Prod.snd) := by rw [hν]; infer_instance
  obtain ⟨K, hK, hj, hfield⟩ := full_slit_kernel hB hL p B hball
  let := hK
  have hj' := record_kernel_restrict (arcCampbell p B) Prod.snd H
    measurable_snd (P205.arc_lift_aem hB p B) K hj hE
  apply recovers_field_of_conditional_rigidity_sfinite M Prod.snd H
    measurable_snd.aemeasurable hH _
    ((N21_2Fin.measurable_reduce commonPeriod).comp hF) F hF K hj'
  have hgeom : ∀ᵐ a ∂M.map Prod.snd,
      a.arc.Simple ∧ a.arc.start ≠ a.arc.finish ∧ a ∈ E := by
    let := arcSample_standardBorel
    let : Nonempty ArcSample :=
      ⟨(((reduceField commonPeriod 0, fun _ => none), defaultWall), ⟨Curve.const (pt 0), 0⟩)⟩
    let : SigmaFinite (arcCampbell p B) := (hL p B hball).2.2.2.2.2.1
    apply N22_1.ae_map_pred_source_sigmaFinite measurable_snd
    filter_upwards [ae_restrict_of_ae (arcCampbell_proper hB hL p B hball),
      ae_restrict_mem (measurable_snd hE)] with x hx hxe
    exact ⟨hx.1, hx.2.1, hxe⟩
  have hfield' : ∀ᵐ a ∂M.map Prod.snd,
      (K a).map (restrictField (slitWindow a.arc)) =
        gffLaw (slitWindow a.arc) (slitMean a) := by
    rw [hν]
    exact ae_restrict_of_ae hfield
  have hzeroK : ∀ᵐ a ∂M.map Prod.snd,
      ∀ᵐ h ∂K a, restrictField O (G h) = 0 := by
    apply Measure.ae_ae_of_ae_compProd (p := fun x : ArcData × PlaneField =>
      restrictField O (G x.2) = 0)
    rw [← hj']
    exact (ae_map_iff (measurable_snd.aemeasurable.prodMk hH)
      (measurableSet_eq_fun
        ((N25_2.measurable_restrictField le_top).comp (hG.comp measurable_snd))
        measurable_const)).mpr hzero
  filter_upwards [hgeom, hfield', hzeroK] with a ha hfielda hza
  intro ν hl hr hq
  apply gaussian_remainder_rigidity (O := O) ν (P205.roundChart_spec ha.1 ha.2.1)
    (P204.slitWindow_points a.arc) (P204.slitWindow_admissible ha.1)
    (P204.slitMean_locallyIntegrable ha.1) measurable_fst.aemeasurable
    measurable_snd.aemeasurable
  · rw [hl, hfielda]
  · rw [hr, hfielda]
  · rw [frontier_compl]
    apply subset_trans frontier_subset_closure
    have hclosed : IsClosed a.arc.trace :=
      (isCompact_Icc.image (N17_2Window.continuous_run a.arc)).isClosed
    rw [hclosed.closure_eq]
    exact hEO a ha.2.2
  · have hlz : ∀ᵐ x ∂ν.map Prod.fst, restrictField O (G x) = 0 := by
      rw [hl]; exact hza
    have hrz : ∀ᵐ x ∂ν.map Prod.snd, restrictField O (G x) = 0 := by
      rw [hr]; exact hza
    exact (ae_of_ae_map measurable_fst.aemeasurable hlz).and
      (ae_of_ae_map measurable_snd.aemeasurable hrz)
  · exact hq

end CriticalFK.P206
