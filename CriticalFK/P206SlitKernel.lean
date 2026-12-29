import CriticalFK.P206CharacterWindows
import CriticalFK.P206SideKernel
import CriticalFK.P206ShapeCover
import CriticalFK.P204SlitMean

/-! The slit prescription determines a genuine conditional Gaussian kernel
on every fixed interior window, without measurable chart selection. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal
namespace CriticalFK.P206
open S10

theorem greenCov_smul_supported {U : Window} (hU : LQGMetric.ZBAdmissible U)
    (φ : PlaneTest) (hφ : tsupport φ ⊆ points U) (c : ℝ) :
    greenCov (points U) (c • φ : PlaneTest) (c • φ : PlaneTest) =
      c ^ 2 * greenCov (points U) φ φ := by
  let ψ := asTest U φ
  have he : (ψ : ℂ → ℝ) = φ := Lib.N2_3.coe_asTest φ hφ
  have hs : ((c • ψ : Test U) : ℂ → ℝ) = (c • φ : PlaneTest) := by
    ext z
    change c * ψ z = c * φ z
    rw [show ψ z = φ z from congrFun he z]
  rw [← he, ← hs, Lib.N26_1Fin.greenCov_smul_left hU le_rfl,
    Lib.N26_1Fin.greenCov_comm hU le_rfl ψ (c • ψ),
    Lib.N26_1Fin.greenCov_smul_left hU le_rfl]
  ring

theorem slit_character_scaled (hB : S10.U6_1b) (hL : S10.L6_2_initial)
    (p : Bool) (B : Window) (hball : CoordinateBall B)
    {E : Set ArcData} (hE : MeasurableSet E)
    (hfin : arcCampbell p B (Prod.snd ⁻¹' E) < ∞)
    (φ : PlaneTest) (hφ : ∀ a ∈ E, tsupport φ ⊆ points (slitWindow a.arc)) (c : ℝ) :
    (∫ x in Prod.snd ⁻¹' E, cis (c * liftAtWall x.1.1.1 x.1.2 φ) ∂arcCampbell p B) =
      ∫ x in Prod.snd ⁻¹' E,
        charGaussian (c * ∫ z, slitMean x.2 z * φ z)
          (c ^ 2 * greenCov (points (slitWindow x.2.arc)) φ φ) ∂arcCampbell p B := by
  have hh := (hL p B hball).2.2.2.2.2.2.2.2.1 E hE hfin (c • φ)
    (fun a ha => (P205.tsupport_smul c φ).trans (hφ a ha))
  simp only [map_smul, smul_eq_mul] at hh
  rw [hh]
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae (arcCampbell_proper hB hL p B hball),
    ae_restrict_mem (measurable_snd hE)] with x hx hxe
  rw [greenCov_smul_supported (P204.slitWindow_admissible hx.1) φ (hφ x.2 hxe) c]
  congr 1
  rw [← integral_const_mul]
  apply integral_congr_ae
  exact ae_of_all _ fun z => by change _ * (c * _) = c * (_ * _); ring

theorem gff_restriction_character_mean {U V : Window}
    (hU : LQGMetric.ZBAdmissible U) (hVU : V ≤ U)
    {m : ℂ → ℝ} (hm : LocallyIntegrableOn m (points U)) (φ : Test V) :
    (∫ T, cis (T φ) ∂(gffLaw U m).map (restrictField V)) =
      charGaussian (∫ z, m z * φ z) (greenCov (points U) φ φ) := by
  rw [integral_map (f := fun T : Fld V => cis (T φ))
    (Lib.N25_2.measurable_restrictField hVU).aemeasurable
    (Lib.N27_1Fin.cis_cont.measurable.comp (LQGMetric.measurable_distOn_apply φ)).aestronglyMeasurable]
  simp only [Lib.N2_3R.restrictField_apply hVU]
  have hh := Lib.N26_1Fin.gff_char hU (Lib.N25_2.gff_gffLaw hU hm) (asTest U φ)
  change (∫ T, cis (T (asTest U φ)) ∂gffLaw U m) = _ at hh
  rw [hh, Lib.N2_3.coe_asTest φ (φ.tsupport_subset.trans hVU)]

theorem slit_kernel_character (hB : S10.U6_1b) (hL : S10.L6_2_initial)
    (p : Bool) (B : Window) (hball : CoordinateBall B)
    (V : Window) (E : Set ArcData) (hE : MeasurableSet E)
    (hEV : ∀ a ∈ E, V ≤ slitWindow a.arc)
    (K : Kernel ArcData (Fld V)) [IsMarkovKernel K]
    (hj : ((arcCampbell p B).restrict (Prod.snd ⁻¹' E)).map
      (fun x => (x.2, restrictField V (liftAtWall x.1.1.1 x.1.2))) =
      (((arcCampbell p B).restrict (Prod.snd ⁻¹' E)).map Prod.snd).compProd K)
    (φ : Test V) :
    ∀ᵐ a ∂((arcCampbell p B).restrict (Prod.snd ⁻¹' E)).map Prod.snd,
      (∫ T, cis (T φ) ∂K a) =
        charGaussian (∫ z, slitMean a z * φ z)
          (greenCov (points (slitWindow a.arc)) φ φ) := by
  let M := (arcCampbell p B).restrict (Prod.snd ⁻¹' E)
  let := arcSample_standardBorel
  let := arc_standardBorel
  let : Nonempty ArcSample :=
    ⟨(((reduceField commonPeriod 0, fun _ => none), defaultWall), ⟨Curve.const (pt 0), 0⟩)⟩
  let : SigmaFinite (arcCampbell p B) := (hL p B hball).2.2.2.2.2.1
  let : SigmaFinite ((arcCampbell p B).map Prod.snd) :=
    (hL p B hball).2.2.2.2.2.2.2.2.2.2.2
  let : SigmaFinite (M.map Prod.snd) := by
    rw [show M.map Prod.snd = ((arcCampbell p B).map Prod.snd).restrict E from
      (Measure.restrict_map measurable_snd hE).symm]
    infer_instance
  have hH : AEMeasurable (fun x : ArcSample =>
      restrictField V (liftAtWall x.1.1.1 x.1.2)) M :=
    (Lib.N25_2.measurable_restrictField le_top).comp_aemeasurable
      (P205.arc_lift_aem hB p B).restrict
  apply kernel_gaussian_character_of_windows M Prod.snd _ measurable_snd hH K hj
    (fun T => T φ) (LQGMetric.measurable_distOn_apply φ)
    (fun a => ∫ z, slitMean a z * φ z)
    (fun a => greenCov (points (slitWindow a.arc)) φ φ)
  · apply Lib.N22_1.ae_map_pred_source_sigmaFinite measurable_snd
    filter_upwards [ae_restrict_of_ae (arcCampbell_proper hB hL p B hball),
      ae_restrict_mem (measurable_snd hE)] with x hx hxe
    have he := Lib.N2_3.coe_asTest φ (φ.tsupport_subset.trans (hEV x.2 hxe))
    have hn := Lib.N26_1Fin.greenCov_nonneg (P204.slitWindow_admissible hx.1)
      le_rfl (asTest (slitWindow x.2.arc) φ)
    rwa [he] at hn
  · intro F hF hfin c
    have he := Lib.N2_3.coe_asTest φ (φ.tsupport_subset.trans (show V ≤ ⊤ from le_top))
    have hfin' : arcCampbell p B (Prod.snd ⁻¹' (F ∩ E)) < ∞ := by
      simpa only [M, Measure.restrict_apply (measurable_snd hF), preimage_inter] using hfin
    have hh := slit_character_scaled hB hL p B hball (hF.inter hE) hfin'
      (asTest ⊤ φ) (fun a ha => by
        rw [he]
        exact φ.tsupport_subset.trans (hEV a ha.2)) c
    simpa only [M, Measure.restrict_restrict (measurable_snd hF), ← preimage_inter,
      Lib.N2_3R.restrictField_apply le_top, he] using hh

theorem kernel_eq_slit_restriction {ν : Measure ArcData}
    (V : Window) (K : Kernel ArcData (Fld V)) [IsMarkovKernel K]
    (hgood : ∀ᵐ a ∂ν, a.arc.Simple ∧ V ≤ slitWindow a.arc)
    (hchar : ∀ φ : Test V, ∀ᵐ a ∂ν,
      (∫ T, cis (T φ) ∂K a) = charGaussian (∫ z, slitMean a z * φ z)
        (greenCov (points (slitWindow a.arc)) φ φ)) :
    ∀ᵐ a ∂ν, K a =
      (gffLaw (slitWindow a.arc) (slitMean a)).map (restrictField V) := by
  let test : (Σ t : Finset (ℕ × ℕ), (t → ℚ)) → Test V :=
    fun j => ∑ i : j.1, (j.2 i : ℝ) • LQGMetric.distGen V i
  have hall := ae_all_iff.mpr fun j => hchar (test j)
  filter_upwards [hall, hgood] with a ha hg
  let : IsProbabilityMeasure (gffLaw (slitWindow a.arc) (slitMean a)) :=
    Lib.N25_2.isProbabilityMeasure_gffLaw (P204.slitWindow_admissible hg.1)
      (P204.slitMean_locallyIntegrable hg.1)
  apply InteractingSLE.RandomTest.ext_of_integral_cexp_rat
  intro t q
  have he : ∀ x : ℝ, Complex.exp (Complex.I * (x : ℂ)) = cis x := fun x => by
    rw [Lib.N26_1Fin.cis_eq_exp, mul_comm]
  simp only [he]
  exact (ha ⟨t, q⟩).trans (gff_restriction_character_mean
    (P204.slitWindow_admissible hg.1) hg.2 (P204.slitMean_locallyIntegrable hg.1) _).symm

/-- A conditional slit field on a fixed interior window, with its arc
record retained and its actual selected real lift. -/
theorem slit_kernel (hB : S10.U6_1b) (hL : S10.L6_2_initial)
    (p : Bool) (B : Window) (hball : CoordinateBall B)
    (V : Window) (E : Set ArcData) (hE : MeasurableSet E)
    (hEV : ∀ a ∈ E, V ≤ slitWindow a.arc) :
    let M := (arcCampbell p B).restrict (Prod.snd ⁻¹' E)
    ∃ K : Kernel ArcData (Fld V), ∃ _ : IsMarkovKernel K,
      M.map (fun x => (x.2, restrictField V (liftAtWall x.1.1.1 x.1.2))) =
        (M.map Prod.snd).compProd K ∧
      ∀ᵐ a ∂M.map Prod.snd,
        K a = (gffLaw (slitWindow a.arc) (slitMean a)).map (restrictField V) := by
  dsimp only
  let M := (arcCampbell p B).restrict (Prod.snd ⁻¹' E)
  let := arcSample_standardBorel
  let := arc_standardBorel
  let := LQGMetric.standardBorelSpace_distOn V
  let : Nonempty (Fld V) := ⟨0⟩
  let : SigmaFinite (arcCampbell p B) := (hL p B hball).2.2.2.2.2.1
  let : SigmaFinite ((arcCampbell p B).map Prod.snd) :=
    (hL p B hball).2.2.2.2.2.2.2.2.2.2.2
  let : SigmaFinite (M.map Prod.snd) := by
    rw [show M.map Prod.snd = ((arcCampbell p B).map Prod.snd).restrict E from
      (Measure.restrict_map measurable_snd hE).symm]
    infer_instance
  have hH : AEMeasurable (fun x : ArcSample =>
      restrictField V (liftAtWall x.1.1.1 x.1.2)) M :=
    (Lib.N25_2.measurable_restrictField le_top).comp_aemeasurable
      (P205.arc_lift_aem hB p B).restrict
  obtain ⟨K, hK, hj⟩ := exists_record_kernel M Prod.snd _ measurable_snd hH
  let := hK
  refine ⟨K, hK, hj, kernel_eq_slit_restriction V K ?_
    (slit_kernel_character hB hL p B hball V E hE hEV K hj)⟩
  let : Nonempty ArcSample :=
    ⟨(((reduceField commonPeriod 0, fun _ => none), defaultWall), ⟨Curve.const (pt 0), 0⟩)⟩
  apply Lib.N22_1.ae_map_pred_source_sigmaFinite measurable_snd
  filter_upwards [ae_restrict_of_ae (arcCampbell_proper hB hL p B hball),
    ae_restrict_mem (measurable_snd hE)] with x hx hxe
  exact ⟨hx.1, hEV x.2 hxe⟩

end CriticalFK.P206
