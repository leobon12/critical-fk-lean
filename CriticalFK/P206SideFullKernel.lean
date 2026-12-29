import CriticalFK.P206SlitFullKernel
import CriticalFK.P206SideKernel
import MoT.S05M2A

/-! The one-wall prescription on its entire side domain, on one common
event of full measure. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
namespace CriticalFK.P206
open S10

theorem measurable_sideWindow (s : Side) :
    Measurable (fun W : S10.Wall => sideWindow W s) :=
  MoT.S05M2.window_iff.mpr fun _ _ _ =>
    measurableSet_side (isCompact_closedBall _ _) s

theorem measurableSet_window_le (V : Window) :
    MeasurableSet {U : Window | V ≤ U} := by
  have hm : MeasurableSet {U : Window | (points V \ points U).Nonempty} :=
    MeasurableSpace.measurableSet_generateFrom ⟨points V, V.isOpen, rfl⟩
  convert hm.compl using 1
  ext U
  simp only [mem_setOf_eq, mem_compl_iff, not_nonempty_iff_eq_empty, sdiff_eq_empty]
  rfl

theorem full_side_kernel_restrictions (hB : S10.U6_1b) (p : Bool) (s : Side)
    (K : Kernel S10.Wall PlaneField) [IsMarkovKernel K]
    (hj : (wallCampbell (preliminaryLaw p)).map
      (fun x => (x.2, liftAtWall x.1.1 x.2)) =
      ((wallCampbell (preliminaryLaw p)).map Prod.snd).compProd K) :
    ∀ᵐ W ∂(wallCampbell (preliminaryLaw p)).map Prod.snd,
      (K W).map (restrictField (sideWindow W s)) =
        gffLaw (sideWindow W s) (fun _ => W.datum s) := by
  let := palm_standardBorel
  let := wall_standardBorel
  let : Nonempty PalmSample := ⟨((reduceField commonPeriod 0, fun _ => none), defaultWall)⟩
  let : SigmaFinite (wallCampbell (preliminaryLaw p)) := (hB p).1.2.2.2.2.2.1
  let : SigmaFinite ((wallCampbell (preliminaryLaw p)).map Prod.snd) :=
    (hB p).1.2.2.2.2.2.2.2.2.2
  have hH := P205.wall_lift_aem hB p
  have hlocal : ∀ F : Lib.N27_3Fin.Rat3,
      ∀ᵐ W ∂(wallCampbell (preliminaryLaw p)).map Prod.snd,
      Lib.N27_3Fin.Bq F ≤ sideWindow W s →
        (K W).map (restrictField (Lib.N27_3Fin.Bq F)) =
          (gffLaw (sideWindow W s) (fun _ => W.datum s)).map
            (restrictField (Lib.N27_3Fin.Bq F)) := by
    intro F
    let V := Lib.N27_3Fin.Bq F
    let E : Set S10.Wall := {W | V ≤ sideWindow W s}
    have hE : MeasurableSet E := (measurable_sideWindow s) (measurableSet_window_le V)
    let M := (wallCampbell (preliminaryLaw p)).restrict (Prod.snd ⁻¹' E)
    let K' := K.map (restrictField V)
    let : IsMarkovKernel K' := Kernel.IsMarkovKernel.map K
      (Lib.N25_2.measurable_restrictField (show V ≤ ⊤ from le_top))
    have hr := record_kernel_restrict (wallCampbell (preliminaryLaw p)) Prod.snd _
      measurable_snd hH K hj hE
    have hν : M.map Prod.snd =
        ((wallCampbell (preliminaryLaw p)).map Prod.snd).restrict E :=
      (Measure.restrict_map measurable_snd hE).symm
    let : SigmaFinite (M.map Prod.snd) := by rw [hν]; infer_instance
    have hj' := record_kernel_map M Prod.snd _ measurable_snd hH.restrict K hr
      (Lib.N25_2.measurable_restrictField (show V ≤ ⊤ from le_top))
    have hg : ∀ᵐ W ∂M.map Prod.snd, W.Valid ∧ V ≤ sideWindow W s := by
      apply Lib.N22_1.ae_map_pred_source_sigmaFinite measurable_snd
      filter_upwards [ae_restrict_of_ae (P204.wallCampbell_valid_of hB p),
        ae_restrict_mem (measurable_snd hE)] with x hx hxe
      exact ⟨hx, hxe⟩
    have hH' : AEMeasurable (fun x : PalmSample => restrictField V
        (liftAtWall x.1.1 x.2)) M :=
      (Lib.N25_2.measurable_restrictField (show V ≤ ⊤ from le_top)).comp_aemeasurable
        hH.restrict
    have heq := kernel_eq_gff_restriction s V K' hg
      (side_kernel_character (hB p).1.2.2.2.2.2.2.2.1 s V E hE
        (fun _ h => h) hH' K' hj' hg)
    rw [hν] at heq
    have heq' := (ae_restrict_iff' hE).mp heq
    filter_upwards [heq'] with W hW hVW
    simpa only [K', Kernel.map_apply _ (Lib.N25_2.measurable_restrictField le_top)]
      using hW hVW
  have hvalid : ∀ᵐ W ∂(wallCampbell (preliminaryLaw p)).map Prod.snd, W.Valid := by
    apply Lib.N22_1.ae_map_pred_source_sigmaFinite measurable_snd
    exact P204.wallCampbell_valid_of hB p
  filter_upwards [ae_all_iff.mpr hlocal, hvalid] with W hW hv
  let : IsProbabilityMeasure (gffLaw (sideWindow W s) (fun _ => W.datum s)) :=
    Lib.N25_2.isProbabilityMeasure_gffLaw (side_admissible hv s)
      ((locallyIntegrable_const _).locallyIntegrableOn _)
  apply field_law_of_local_restrictions
  intro F hF
  rw [Measure.map_map (Lib.N25_2.measurable_restrictField hF)
    (Lib.N25_2.measurable_restrictField le_top)]
  have he : (restrictField (Lib.N27_3Fin.Bq F)) ∘
      (restrictField (sideWindow W s) : PlaneField → _) =
      (restrictField (Lib.N27_3Fin.Bq F) : PlaneField → _) := by
    funext T
    exact Lib.N27_3.restrictField_restrict hF le_top T
  rw [he]
  exact hW F hF

theorem full_side_kernel (hB : S10.U6_1b) (p : Bool) (s : Side) :
    ∃ K : Kernel S10.Wall PlaneField, ∃ _ : IsMarkovKernel K,
      (wallCampbell (preliminaryLaw p)).map
        (fun x => (x.2, liftAtWall x.1.1 x.2)) =
        ((wallCampbell (preliminaryLaw p)).map Prod.snd).compProd K ∧
      ∀ᵐ W ∂(wallCampbell (preliminaryLaw p)).map Prod.snd,
        (K W).map (restrictField (sideWindow W s)) =
          gffLaw (sideWindow W s) (fun _ => W.datum s) := by
  let := LQGMetric.standardBorelSpace_distOn (⊤ : Window)
  let : Nonempty PlaneField := ⟨0⟩
  let : SigmaFinite ((wallCampbell (preliminaryLaw p)).map Prod.snd) :=
    (hB p).1.2.2.2.2.2.2.2.2.2
  obtain ⟨K, hK, hj⟩ := exists_record_kernel (wallCampbell (preliminaryLaw p)) Prod.snd _
    measurable_snd (P205.wall_lift_aem hB p)
  let := hK
  exact ⟨K, hK, hj, full_side_kernel_restrictions hB p s K hj⟩

end CriticalFK.P206
