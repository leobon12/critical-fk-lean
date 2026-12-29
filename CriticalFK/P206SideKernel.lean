import CriticalFK.P206SideDomains
import CriticalFK.P206Disintegrate
import CriticalFK.P205Lift
import CriticalFK.P202Fibre
import IGBlueprint.Lib.N22_1AeMapSourceSigma
import IGBlueprint.Lib.N37_4FinLawInhA

/-! Disintegrating the one-wall prescription on a fixed interior window. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter IGBlueprint
open scoped ENNReal
namespace CriticalFK.P206
open S10

theorem side_character {M : Measure PalmSample} (h : SideGaussian M)
    {E : Set S10.Wall} (hE : MeasurableSet E) (hfin : M (Prod.snd ⁻¹' E) < ∞)
    (s : Side) (φ : PlaneTest)
    (hφ : ∀ W ∈ E, tsupport φ ⊆ points (sideWindow W s)) :
    (∫ x in Prod.snd ⁻¹' E, cis (liftAtWall x.1.1 x.2 φ) ∂M) =
      ∫ x in Prod.snd ⁻¹' E,
        charGaussian (x.2.datum s * mass φ)
          (greenCov (points (sideWindow x.2 s)) φ φ) ∂M := by
  have hz : tsupport ((0 : PlaneTest) : ℂ → ℝ) = ∅ := by
    rw [tsupport_eq_empty_iff]; rfl
  have hm : mass (0 : PlaneTest) = 0 := by simp [IGBlueprint.mass]
  have hzero : ((0 : PlaneTest) : ℂ → ℝ) = 0 := rfl
  cases s with
  | left =>
    have hh := h E hE hfin φ 0 fun W hW => ⟨hφ W hW, by rw [hz]; exact empty_subset _⟩
    simpa only [map_zero, add_zero, hm, mul_zero, hzero, P205.green_zero] using hh
  | right =>
    have hh := h E hE hfin 0 φ fun W hW => ⟨by rw [hz]; exact empty_subset _, hφ W hW⟩
    simpa only [map_zero, zero_add, hm, mul_zero, hzero, P205.green_zero] using hh

theorem measurable_datum (s : Side) : Measurable fun W : S10.Wall => W.datum s :=
  (measurable_from_top (f := fun l : ℤ => sideHeight (integerHeight l) s)).comp
    measurable_wallCode.snd.snd

theorem measurable_side_character (s : Side) (φ : ℂ → ℝ) (m : ℝ) :
    Measurable fun W : S10.Wall =>
      charGaussian (W.datum s * m) (greenCov (points (sideWindow W s)) φ φ) := by
  have hc : Continuous fun x : ℝ × ℝ => charGaussian x.1 x.2 := by
    unfold charGaussian; fun_prop
  exact hc.measurable.comp (((measurable_datum s).mul_const m).prodMk
    (measurable_green_side s φ φ))

theorem gff_restriction_character {U V : Window}
    (hU : LQGMetric.ZBAdmissible U) (hVU : V ≤ U) (c : ℝ) (φ : Test V) :
    (∫ T, cis (T φ) ∂(gffLaw U (fun _ => c)).map (restrictField V)) =
      charGaussian (c * mass φ) (greenCov (points U) φ φ) := by
  have hc : LocallyIntegrableOn (fun _ : ℂ => c) (points U) :=
    (locallyIntegrable_const c).locallyIntegrableOn (points U)
  rw [integral_map (f := fun T : Fld V => cis (T φ)) (Lib.N25_2.measurable_restrictField hVU).aemeasurable
    (Lib.N27_1Fin.cis_cont.measurable.comp (LQGMetric.measurable_distOn_apply φ)).aestronglyMeasurable]
  simp only [Lib.N2_3R.restrictField_apply hVU]
  have hh := Lib.N26_1Fin.gff_char hU (Lib.N25_2.gff_gffLaw hU hc) (asTest U φ)
  change (∫ x, cis (x (asTest U φ)) ∂gffLaw U (fun _ => c)) = _ at hh
  rw [hh]
  have he : (asTest U φ : ℂ → ℝ) = φ := Lib.N2_3.coe_asTest φ (φ.tsupport_subset.trans hVU)
  rw [he, integral_const_mul]
  rfl

theorem side_kernel_character
    {M : Measure PalmSample} (hG : SideGaussian M)
    (s : Side) (V : Window) (E : Set S10.Wall) (hE : MeasurableSet E)
    (hEV : ∀ W ∈ E, V ≤ sideWindow W s)
    [SigmaFinite ((M.restrict (Prod.snd ⁻¹' E)).map Prod.snd)]
    (hH : AEMeasurable (fun x : PalmSample => restrictField V (liftAtWall x.1.1 x.2))
      (M.restrict (Prod.snd ⁻¹' E)))
    (K : Kernel S10.Wall (Fld V)) [IsMarkovKernel K]
    (hj : (M.restrict (Prod.snd ⁻¹' E)).map
      (fun x => (x.2, restrictField V (liftAtWall x.1.1 x.2))) =
      ((M.restrict (Prod.snd ⁻¹' E)).map Prod.snd).compProd K)
    (hgood : ∀ᵐ W ∂(M.restrict (Prod.snd ⁻¹' E)).map Prod.snd,
      W.Valid ∧ V ≤ sideWindow W s) (φ : Test V) :
    ∀ᵐ W ∂(M.restrict (Prod.snd ⁻¹' E)).map Prod.snd,
      (∫ T, cis (T φ) ∂K W) =
        charGaussian (W.datum s * mass φ) (greenCov (points (sideWindow W s)) φ φ) := by
  let μ := M.restrict (Prod.snd ⁻¹' E)
  let H := fun x : PalmSample => restrictField V (liftAtWall x.1.1 x.2)
  have hc : Measurable (fun T : Fld V => cis (T φ)) :=
    Lib.N27_1Fin.cis_cont.measurable.comp (LQGMetric.measurable_distOn_apply φ)
  apply kernel_character_of_windows μ Prod.snd H measurable_snd hH K hj
    (fun T => cis (T φ)) hc (fun _ => (Lib.N27_1Fin.norm_cis_one _).le)
    _ (measurable_side_character s φ (mass φ)).aestronglyMeasurable
  · filter_upwards [hgood] with W hW
    apply P202.norm_charGaussian_le
    have he : (asTest (sideWindow W s) φ : ℂ → ℝ) = φ :=
      Lib.N2_3.coe_asTest φ (φ.tsupport_subset.trans hW.2)
    have hv := Lib.N26_1Fin.greenCov_nonneg (side_admissible hW.1 s)
      le_rfl (asTest (sideWindow W s) φ)
    rwa [he] at hv
  · intro F hF hfin
    have he : (asTest ⊤ φ : ℂ → ℝ) = φ :=
      Lib.N2_3.coe_asTest φ (φ.tsupport_subset.trans le_top)
    have hmass : mass (asTest ⊤ φ) = mass φ := by unfold mass; rw [he]
    have hfin' : M (Prod.snd ⁻¹' (F ∩ E)) < ∞ := by
      simpa only [μ, Measure.restrict_apply (measurable_snd hF), preimage_inter] using hfin
    have hh := side_character hG
      (hF.inter hE) hfin' s (asTest ⊤ φ) (fun W hW => by
        rw [he]; exact φ.tsupport_subset.trans (hEV W hW.2))
    simpa only [μ, H, Measure.restrict_restrict (measurable_snd hF),
      ← preimage_inter, Lib.N2_3R.restrictField_apply le_top, hmass, he] using hh

theorem kernel_eq_gff_restriction {ν : Measure S10.Wall}
    (s : Side) (V : Window) (K : Kernel S10.Wall (Fld V)) [IsMarkovKernel K]
    (hgood : ∀ᵐ W ∂ν, W.Valid ∧ V ≤ sideWindow W s)
    (hchar : ∀ φ : Test V, ∀ᵐ W ∂ν,
      (∫ T, cis (T φ) ∂K W) = charGaussian (W.datum s * mass φ)
        (greenCov (points (sideWindow W s)) φ φ)) :
    ∀ᵐ W ∂ν, K W =
      (gffLaw (sideWindow W s) (fun _ => W.datum s)).map (restrictField V) := by
  classical
  let test : (Σ t : Finset (ℕ × ℕ), (t → ℚ)) → Test V :=
    fun j => ∑ i : j.1, (j.2 i : ℝ) • LQGMetric.distGen V i
  let character : S10.Wall → Test V → ℂ := fun W φ =>
    charGaussian (W.datum s * mass φ) (greenCov (points (sideWindow W s)) φ φ)
  have hall : ∀ᵐ W ∂ν, ∀ j : Σ t : Finset (ℕ × ℕ), (t → ℚ),
      (∫ T, cis (T (test j)) ∂K W) = character W (test j) :=
    ae_all_iff.mpr fun j => hchar (test j)
  filter_upwards [hall, hgood] with W hw hg
  let : IsProbabilityMeasure (gffLaw (sideWindow W s) (fun _ => W.datum s)) :=
    Lib.N25_2.isProbabilityMeasure_gffLaw (side_admissible hg.1 s)
      ((locallyIntegrable_const _).locallyIntegrableOn _)
  apply InteractingSLE.RandomTest.ext_of_integral_cexp_rat
  intro t q
  have he : ∀ x : ℝ, Complex.exp (Complex.I * (x : ℂ)) = cis x := fun x => by
    rw [Lib.N26_1Fin.cis_eq_exp, mul_comm]
  simp only [he]
  exact (hw ⟨t, q⟩).trans (gff_restriction_character (side_admissible hg.1 s) hg.2 _ _).symm


/-- The conditional law on a fixed collar, on any measurable set of walls
whose indicated side contains that collar. -/
theorem side_kernel (hB : S10.U6_1b) (p : Bool) (s : Side) (V : Window)
    (E : Set S10.Wall) (hE : MeasurableSet E)
    (hEV : ∀ W ∈ E, V ≤ sideWindow W s) :
    let M := (wallCampbell (preliminaryLaw p)).restrict (Prod.snd ⁻¹' E)
    ∃ K : Kernel S10.Wall (Fld V), ∃ _ : IsMarkovKernel K,
      M.map (fun x => (x.2, restrictField V (liftAtWall x.1.1 x.2))) =
        (M.map Prod.snd).compProd K ∧
      ∀ᵐ W ∂M.map Prod.snd,
        K W = (gffLaw (sideWindow W s) (fun _ => W.datum s)).map (restrictField V) := by
  classical
  dsimp only
  let M := (wallCampbell (preliminaryLaw p)).restrict (Prod.snd ⁻¹' E)
  let ν := M.map Prod.snd
  let H := fun x : PalmSample => restrictField V (liftAtWall x.1.1 x.2)
  let := palm_standardBorel
  let := wall_standardBorel
  let := LQGMetric.standardBorelSpace_distOn V
  let : Nonempty PalmSample := ⟨((reduceField commonPeriod 0, fun _ => none), defaultWall)⟩
  let : Nonempty (Fld V) := ⟨0⟩
  let : SigmaFinite (wallCampbell (preliminaryLaw p)) := (hB p).1.2.2.2.2.2.1
  let : SigmaFinite ((wallCampbell (preliminaryLaw p)).map Prod.snd) :=
    (hB p).1.2.2.2.2.2.2.2.2.2
  have hν : ν = ((wallCampbell (preliminaryLaw p)).map Prod.snd).restrict E :=
    (Measure.restrict_map measurable_snd hE).symm
  let : SigmaFinite ν := by rw [hν]; infer_instance
  have hH : AEMeasurable H M :=
    (Lib.N25_2.measurable_restrictField (show V ≤ ⊤ from le_top)).comp_aemeasurable
      ((P205.wall_lift_aem hB p).mono_measure Measure.restrict_le_self)
  obtain ⟨K, hK, hj⟩ := exists_record_kernel M Prod.snd H measurable_snd hH
  let := hK
  refine ⟨K, hK, hj, ?_⟩
  have hgood : ∀ᵐ W ∂ν, W.Valid ∧ V ≤ sideWindow W s := by
    apply Lib.N22_1.ae_map_pred_source_sigmaFinite measurable_snd
    filter_upwards [ae_restrict_of_ae (P204.wallCampbell_valid_of hB p),
      ae_restrict_mem (measurable_snd hE)] with x hx hxe
    exact ⟨hx, hEV x.2 hxe⟩
  have hchar := side_kernel_character (hB p).1.2.2.2.2.2.2.2.1 s V E hE hEV hH K hj hgood
  exact kernel_eq_gff_restriction s V K hgood hchar

end CriticalFK.P206
