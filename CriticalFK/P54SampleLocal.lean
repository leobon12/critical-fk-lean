import CriticalFK.P54SampleTransport
import CriticalFK.P54Consequences
import Mathlib.Probability.Distributions.Gaussian.Real

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P54
open S01 MoT.S03S2

theorem sampledWindow_le_deleted : sampledPlaneWindow ≤ deletedPlane := by
  intro z hz
  apply (P50.mem_deleted z).mpr
  exact fun he => interior_subset hz (by simp [he])

theorem gaussian_translation_density : SmoothTranslationDensity (gaussianPDFReal 0 1) := by
  refine ⟨?_, fun s => gaussianPDFReal_pos 0 1 s one_ne_zero,
    integrable_gaussianPDFReal 0 1, integral_gaussianPDFReal_eq_one 0 one_ne_zero⟩
  unfold gaussianPDFReal
  fun_prop

def unchargedSampleLaw : Measure (Fld sampledPlaneWindow) :=
  (planeSampleLaw.map normalizedSampleField).map (restrictField sampledPlaneWindow)

theorem unchargedSample_localAC (h26 : S01.P2_6) (h22 : S01.L2_2) (h28 : S01.L2_8) :
    LocalAC sampledPlaneWindow unchargedSampleLaw := by
  apply (P40.D2_1_of _ _).mpr
  intro z hz
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp sampledPlaneWindow.isOpen z hz
  let V := diskWindow z (r / 2)
  have hV : IsCompact (closure (points V)) := (P53.disk_inside (show r / 2 < r by linarith)).1
  have hVW : closure (points V) ⊆ points sampledPlaneWindow :=
    (P53.disk_inside (show r / 2 < r by linarith)).2.trans hball
  have hVW' : V ≤ sampledPlaneWindow := subset_closure.trans hVW
  have hVD : V ≤ deletedPlane := hVW'.trans sampledWindow_le_deleted
  have hne : (points V).Nonempty := ⟨z, Metric.mem_ball_self (half_pos hr)⟩
  obtain ⟨ρ, hρ⟩ := P40.exists_pin V hne
  have ha := normalized_translated_pinned_ac h28 gaussian_translation_density
    (translatedOneSampleLaw_nonzero h26 h22 _) hV hVW ρ hρ hne
  have he : (translatedOneSampleLaw (gaussianPDFReal 0 1)).map
      (fun p => pin ρ (restrictField V (normalizedTranslatedField p))) =
      unchargedSampleLaw.map (fun h => pin ρ (restrictField V h)) := by
    calc
      _ = ((translatedOneSampleLaw (gaussianPDFReal 0 1)).map normalizedTranslatedField).map
          (fun h => pin ρ (restrictField V h)) :=
        (Measure.map_map (P40.measurable_pin_restrict hVD ρ)
          measurable_normalizedTranslatedField).symm
      _ = (planeSampleLaw.map normalizedSampleField).map
          (fun h => pin ρ (restrictField V h)) := by
        rw [translated_normalized_law h26 h22 gaussian_translation_density]
      _ = unchargedSampleLaw.map (fun h => pin ρ (restrictField V h)) := by
        rw [unchargedSampleLaw, Measure.map_map (P40.measurable_pin_restrict hVW' ρ)
          (Lib.N2_3R.measurable_restrictField sampledWindow_le_deleted)]
        congr 1
        funext h
        exact (congrArg (pin ρ) (rest_rest hVW' sampledWindow_le_deleted h)).symm
  rw [he] at ha
  exact ⟨V, ρ, Metric.mem_ball_self (half_pos hr), ⟨hVW', hρ, ha⟩,
    P40.measurable_pin_restrict hVW' ρ⟩

theorem planeSample_state_field (h26 : S01.P2_6) (h22 : S01.L2_2) :
    ∀ᵐ p ∂planeSampleLaw,
      restrictField sampledPlaneWindow (ST2.localField 2 (endMarkedState (p.1, pt p.2)).1) =
        restrictField sampledPlaneWindow (chargedCylinder 2 (normalizedSampleField p)) := by
  filter_upwards [planeSampleLaw_ae_shape h26 critical_round_rep,
    planeSampleLaw_nonzero h26 h22] with p hp hz
  have he := endMarked_localField hz hp
  rw [charged_mul hz] at he
  have hr := congrArg (restrictField sampledPlaneWindow) he
  rw [rest_rest sampledWindow_le_deleted le_top] at hr
  simpa only [normalizedSampleField, mulField_eq _ hz] using hr

theorem chargedSample_law (h26 : S01.P2_6) (h22 : S01.L2_2) (hends : S01.P2_6_ends) :
    sampledPlaneLaw = planeSampleLaw.map (fun p =>
      restrictField sampledPlaneWindow (chargedCylinder 2 (normalizedSampleField p))) := by
  let F : ShapeSample × ST2.Sphere → Fld sampledPlaneWindow :=
    fun p => restrictField sampledPlaneWindow (ST2.localField 2 (endMarkedState p).1)
  have hF : AEMeasurable F endSampleLaw :=
    (measurable_stateField sampledPlaneWindow).comp_aemeasurable hends.2.1
  have hs : Measurable (fun p : ShapeSample × ℂ => (p.1, pt p.2)) :=
    measurable_fst.prodMk (P49.measurable_pt.comp measurable_snd)
  calc
    sampledPlaneLaw = endSampleLaw.map F := by
      rw [sampledPlaneLaw, ← hends.2.2.2]
      exact (measurable_stateField sampledPlaneWindow).aemeasurable.map_map_of_aemeasurable hends.2.1
    _ = planeSampleLaw.map (fun p => F (p.1, pt p.2)) := by
      rw [← planeSampleLaw_map_sphere]
      exact (show AEMeasurable F (planeSampleLaw.map (fun p => (p.1, pt p.2))) from
        planeSampleLaw_map_sphere.symm ▸ hF).map_map_of_aemeasurable hs.aemeasurable
    _ = _ := Measure.map_congr (planeSample_state_field h26 h22)

theorem charged_restrict (h : CylinderField) :
    restrictField sampledPlaneWindow (chargedCylinder 2 h) =
      restrictField sampledPlaneWindow h +
        regular sampledPlaneWindow (fun z => -(2 * Real.log ‖z‖)) := by
  have hc : LocallyIntegrableOn (fun z : ℂ => 2 * Real.log ‖z‖) (points deletedPlane) :=
    loc_cont (continuousOn_const.mul continuousOn_lognorm)
  rw [chargedCylinder, sub_eq_add_neg,
    ← reg_neg (g := fun z : ℂ => 2 * Real.log ‖z‖) hc,
    rest_add sampledWindow_le_deleted,
    rest_reg sampledWindow_le_deleted (g := fun z : ℂ => -(2 * Real.log ‖z‖)) hc.neg]

theorem sampledPlane_localAC_of (h26 : S01.P2_6) (hends : S01.P2_6_ends)
    (h22 : S01.L2_2) (h28 : S01.L2_8) : LocalAC sampledPlaneWindow sampledPlaneLaw := by
  have hF : ContDiffOn ℝ 1 (fun z : ℂ => -(2 * Real.log ‖z‖)) (points sampledPlaneWindow) := by
    intro z hz
    have hz0 := (P50.mem_deleted z).mp (sampledWindow_le_deleted hz)
    exact (contDiffAt_const.mul ((contDiffAt_norm ℝ hz0).log (norm_ne_zero_iff.mpr hz0))).neg.contDiffWithinAt
  have ht := P53.localAC_add (unchargedSample_localAC h26 h22 h28) hF
  have he : unchargedSampleLaw.map (fun h => h +
      regular sampledPlaneWindow (fun z => -(2 * Real.log ‖z‖))) = sampledPlaneLaw := by
    rw [chargedSample_law h26 h22 hends, unchargedSampleLaw,
      Measure.map_map (Lib.N25_2.measurable_add_fld _)
        (Lib.N2_3R.measurable_restrictField sampledWindow_le_deleted),
      Measure.map_map ((Lib.N25_2.measurable_add_fld _).comp
        (Lib.N2_3R.measurable_restrictField sampledWindow_le_deleted)) measurable_normalizedSampleField]
    congr 1
    funext p
    exact (charged_restrict _).symm
  rwa [he] at ht

end CriticalFK.P54
