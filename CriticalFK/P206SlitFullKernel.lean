import CriticalFK.P206SlitKernel
import CriticalFK.P206RecordKernel
import CriticalFK.P206ArcCollars
import IGBlueprint.Lib.N27_3FinRead
import IGBlueprint.Lib.N27_3_FieldTransfer

/-! The slit law on one common full event. A countable family of rational
interior windows permits tests chosen after the arc is observed. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal
namespace CriticalFK.P206
open S10

theorem measurableSet_window_in_slit (V : Window) :
    MeasurableSet {a : ArcData | V ≤ slitWindow a.arc} := by
  have ho : IsOpen (onSphere V) :=
    OnePoint.isOpenEmbedding_coe.isOpenMap _ V.isOpen
  have hm := measurable_arcCode.fst
    (Lib.N79_1Graphs.measurableSet_trace_subset ho.isClosed_compl)
  convert hm using 1
  ext a
  change (V ≤ slitWindow a.arc) ↔ a.arc.trace ⊆ (onSphere V)ᶜ
  constructor
  · intro h z hz hzin
    obtain ⟨w, hw, rfl⟩ := hzin
    have hh := h hw
    change w ∈ points (slitWindow a.arc) at hh
    rw [P204.slitWindow_points] at hh
    exact hh hz
  · intro h z hz
    change z ∈ points (slitWindow a.arc)
    rw [P204.slitWindow_points]
    exact fun hza => h hza ⟨z, hz, rfl⟩

/-- Finite unions of rational balls determine the law on every open domain. -/
theorem field_law_of_local_restrictions {U : Window}
    {μ ν : Measure (Fld U)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ F : Lib.N27_3Fin.Rat3, Lib.N27_3Fin.Bq F ≤ U →
      μ.map (restrictField (Lib.N27_3Fin.Bq F)) =
        ν.map (restrictField (Lib.N27_3Fin.Bq F))) : μ = ν := by
  classical
  apply InteractingSLE.RandomTest.ext_of_integral_cexp_rat
  intro t q
  let ψ : Test U := ∑ i : t, (q i : ℝ) • LQGMetric.distGen U i
  obtain ⟨F, hF, hFU⟩ := Lib.N27_3Fin.exists_Bq
    ψ.hasCompactSupport.isCompact U.isOpen ψ.tsupport_subset
  have hVU : Lib.N27_3Fin.Bq F ≤ U := fun z hz => hFU (subset_closure hz)
  let φ := asTest (Lib.N27_3Fin.Bq F) ψ
  have hφ : (φ : ℂ → ℝ) = ψ := Lib.N2_3.coe_asTest ψ hF
  have he : asTest U φ = ψ := by
    ext z
    rw [Lib.N2_3.coe_asTest φ (φ.tsupport_subset.trans hVU), hφ]
  have hm : Measurable (fun T : Fld (Lib.N27_3Fin.Bq F) =>
      Complex.exp (Complex.I * (T φ : ℂ))) := by
    exact Complex.measurable_exp.comp
      (measurable_const.mul (Complex.measurable_ofReal.comp
        (LQGMetric.measurable_distOn_apply φ)))
  have hμ := integral_map (μ := μ)
    (Lib.N25_2.measurable_restrictField hVU).aemeasurable hm.aestronglyMeasurable
  have hν := integral_map (μ := ν)
    (Lib.N25_2.measurable_restrictField hVU).aemeasurable hm.aestronglyMeasurable
  simp only [Lib.N2_3R.restrictField_apply hVU, he] at hμ hν
  exact hμ.symm.trans ((congrArg (fun m => ∫ T,
    Complex.exp (Complex.I * (T φ : ℂ)) ∂m) (h F hVU)).trans hν)

theorem full_slit_kernel_restrictions (hB : S10.U6_1b) (hL : S10.L6_2_initial)
    (p : Bool) (B : Window) (hball : CoordinateBall B)
    (K : Kernel ArcData PlaneField) [IsMarkovKernel K]
    (hj : (arcCampbell p B).map (fun x => (x.2, liftAtWall x.1.1.1 x.1.2)) =
      ((arcCampbell p B).map Prod.snd).compProd K) :
    ∀ᵐ a ∂(arcCampbell p B).map Prod.snd,
      (K a).map (restrictField (slitWindow a.arc)) =
        gffLaw (slitWindow a.arc) (slitMean a) := by
  let := arcSample_standardBorel
  let := arc_standardBorel
  let : Nonempty ArcSample :=
    ⟨(((reduceField commonPeriod 0, fun _ => none), defaultWall), ⟨Curve.const (pt 0), 0⟩)⟩
  let : SigmaFinite (arcCampbell p B) := (hL p B hball).2.2.2.2.2.1
  let : SigmaFinite ((arcCampbell p B).map Prod.snd) :=
    (hL p B hball).2.2.2.2.2.2.2.2.2.2.2
  have hH := P205.arc_lift_aem hB p B
  have hlocal : ∀ F : Lib.N27_3Fin.Rat3, ∀ᵐ a ∂(arcCampbell p B).map Prod.snd,
      Lib.N27_3Fin.Bq F ≤ slitWindow a.arc →
        (K a).map (restrictField (Lib.N27_3Fin.Bq F)) =
          (gffLaw (slitWindow a.arc) (slitMean a)).map
            (restrictField (Lib.N27_3Fin.Bq F)) := by
    intro F
    let V := Lib.N27_3Fin.Bq F
    let E : Set ArcData := {a | V ≤ slitWindow a.arc}
    have hE : MeasurableSet E := measurableSet_window_in_slit V
    let M := (arcCampbell p B).restrict (Prod.snd ⁻¹' E)
    let K' := K.map (restrictField V)
    let : IsMarkovKernel K' := Kernel.IsMarkovKernel.map K
      (Lib.N25_2.measurable_restrictField (show V ≤ ⊤ from le_top))
    have hr := record_kernel_restrict (arcCampbell p B) Prod.snd _ measurable_snd hH K hj hE
    have hν : M.map Prod.snd = ((arcCampbell p B).map Prod.snd).restrict E :=
      (Measure.restrict_map measurable_snd hE).symm
    let : SigmaFinite (M.map Prod.snd) := by rw [hν]; infer_instance
    have hj' := record_kernel_map M Prod.snd _ measurable_snd hH.restrict K hr
      (Lib.N25_2.measurable_restrictField (show V ≤ ⊤ from le_top))
    have hg : ∀ᵐ a ∂M.map Prod.snd, a.arc.Simple ∧ V ≤ slitWindow a.arc := by
      apply Lib.N22_1.ae_map_pred_source_sigmaFinite measurable_snd
      filter_upwards [ae_restrict_of_ae (arcCampbell_proper hB hL p B hball),
        ae_restrict_mem (measurable_snd hE)] with x hx hxe
      exact ⟨hx.1, hxe⟩
    have heq := kernel_eq_slit_restriction V K' hg
      (slit_kernel_character hB hL p B hball V E hE (fun _ h => h) K' hj')
    rw [hν] at heq
    have heq' := (ae_restrict_iff' hE).mp heq
    filter_upwards [heq'] with a ha hVa
    simpa only [K', Kernel.map_apply _ (Lib.N25_2.measurable_restrictField le_top)] using ha hVa
  have hsimple : ∀ᵐ a ∂(arcCampbell p B).map Prod.snd, a.arc.Simple := by
    apply Lib.N22_1.ae_map_pred_source_sigmaFinite measurable_snd
    exact (arcCampbell_proper hB hL p B hball).mono fun _ hx => hx.1
  filter_upwards [ae_all_iff.mpr hlocal, hsimple] with a ha hs
  let : IsProbabilityMeasure (gffLaw (slitWindow a.arc) (slitMean a)) :=
    Lib.N25_2.isProbabilityMeasure_gffLaw (P204.slitWindow_admissible hs)
      (P204.slitMean_locallyIntegrable hs)
  apply field_law_of_local_restrictions
  intro F hF
  rw [Measure.map_map (Lib.N25_2.measurable_restrictField hF)
    (Lib.N25_2.measurable_restrictField le_top)]
  have he : (restrictField (Lib.N27_3Fin.Bq F)) ∘
      (restrictField (slitWindow a.arc) : PlaneField → _) =
      (restrictField (Lib.N27_3Fin.Bq F) : PlaneField → _) := by
    funext T
    exact Lib.N27_3.restrictField_restrict hF le_top T
  rw [he]
  exact ha F hF

/-- The actual lift, disintegrated given its arc, restricts to the full
slit GFF on one common event of full measure. -/
theorem full_slit_kernel (hB : S10.U6_1b) (hL : S10.L6_2_initial)
    (p : Bool) (B : Window) (hball : CoordinateBall B) :
    ∃ K : Kernel ArcData PlaneField, ∃ _ : IsMarkovKernel K,
      (arcCampbell p B).map (fun x => (x.2, liftAtWall x.1.1.1 x.1.2)) =
        ((arcCampbell p B).map Prod.snd).compProd K ∧
      ∀ᵐ a ∂(arcCampbell p B).map Prod.snd,
        (K a).map (restrictField (slitWindow a.arc)) =
          gffLaw (slitWindow a.arc) (slitMean a) := by
  let := LQGMetric.standardBorelSpace_distOn (⊤ : Window)
  let : Nonempty PlaneField := ⟨0⟩
  let : SigmaFinite ((arcCampbell p B).map Prod.snd) :=
    (hL p B hball).2.2.2.2.2.2.2.2.2.2.2
  obtain ⟨K, hK, hj⟩ := exists_record_kernel (arcCampbell p B) Prod.snd _
    measurable_snd (P205.arc_lift_aem hB p B)
  let := hK
  exact ⟨K, hK, hj, full_slit_kernel_restrictions hB hL p B hball K hj⟩

end CriticalFK.P206
