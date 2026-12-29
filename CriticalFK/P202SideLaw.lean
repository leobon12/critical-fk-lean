import CriticalFK.P202SideWindow
import CriticalFK.P202Fibre
import CriticalFK.P202Lift
import CriticalFK.P205Lift

/-! P202: the conditional law of the lift given the wall is, on each side, the Gaussian field with the datum of
that side. Only the clause `SideGaussian` of `U6_1b` and the sigma-finiteness of the marginal are used. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric LQGMetric
open IGBlueprint hiding Wall
open InteractingSLE.GFF (testIncl coe_testIncl)
open scoped ENNReal

namespace CriticalFK.P202
open S10

/-- The Campbell measure of the preliminary coupling. -/
abbrev cam (p : Bool) : Measure PalmSample := wallCampbell (preliminaryLaw p)

/-- The joint law of the wall and the lift, over a set of walls. -/
def jl (p : Bool) (E : Set Wall) : Measure (Wall × PlaneField) :=
  ((cam p).restrict (Prod.snd ⁻¹' E)).map fun x => (x.2, liftAtWall x.1.1 x.2)

theorem aem_pair (hb : U6_1b) (p : Bool) :
    AEMeasurable (fun x : PalmSample => (x.2, liftAtWall x.1.1 x.2)) (cam p) :=
  measurable_snd.aemeasurable.prodMk (P205.wall_lift_aem hb p)

theorem jl_finite {p : Bool} {E : Set Wall} (hfin : cam p (Prod.snd ⁻¹' E) < ∞) : IsFiniteMeasure (jl p E) := by
  have : IsFiniteMeasure ((cam p).restrict (Prod.snd ⁻¹' E)) := ⟨by rwa [Measure.restrict_apply_univ]⟩
  unfold jl; infer_instance

instance : Nonempty PlaneField := ⟨0⟩

/-- The conditional law of the lift. -/
def lk (p : Bool) (E : Set Wall) [IsFiniteMeasure (jl p E)] : Kernel Wall PlaneField := (jl p E).condKernel

instance (p : Bool) (E : Set Wall) [IsFiniteMeasure (jl p E)] : IsMarkovKernel (lk p E) := by
  unfold lk; infer_instance

theorem lk_joint (p : Bool) (E : Set Wall) [IsFiniteMeasure (jl p E)] : (jl p E).fst ⊗ₘ lk p E = jl p E := by
  unfold lk; exact (jl p E).disintegrate _

theorem jl_fst (hb : U6_1b) (p : Bool) (E : Set Wall) :
    (jl p E).fst = ((cam p).restrict (Prod.snd ⁻¹' E)).map Prod.snd := by
  unfold Measure.fst jl
  rw [AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable (aem_pair hb p).restrict]
  rfl

theorem ae_fst_valid (hb : U6_1b) (p : Bool) (E : Set Wall) [IsFiniteMeasure (jl p E)] :
    ∀ᵐ W ∂(jl p E).fst, W.Valid := by
  have := P206.palm_standardBorel
  have := P206.wall_standardBorel
  have := P206.auxiliary_standardBorel
  have : Nonempty PalmSample := ⟨((Quot.mk _ 0, fun _ => none), defaultWall)⟩
  have : IsFiniteMeasure ((cam p).restrict (Prod.snd ⁻¹' E)) := by
    refine ⟨?_⟩
    have h := measure_lt_top (jl p E) univ
    unfold jl at h
    rwa [Measure.map_apply_of_aemeasurable (aem_pair hb p).restrict MeasurableSet.univ] at h
  rw [jl_fst hb]
  exact ae_map_of measurable_snd (ae_restrict_of_ae ((P209.ae_valid hb p).mono fun _ h => h.1))

section one
variable (hb : U6_1b) (p : Bool) {E : Set Wall} (hE : MeasurableSet E) (hfin : cam p (Prod.snd ⁻¹' E) < ∞) (s : Side)
  [IsFiniteMeasure (jl p E)]
include hb hE hfin

/-- One test. -/
theorem side_one (φ : PlaneTest) : ∀ᵐ W ∂(jl p E).fst, tsupport (φ : ℂ → ℝ) ⊆ points (sw s W) →
    ∫ h, cis (h φ) ∂lk p E W = charGaussian (W.datum s * mass φ) (greenCov (points (sw s W)) φ φ) := by
  set A : Set Wall := {W | tsupport (φ : ℂ → ℝ) ⊆ points (sw s W)} with hAdef
  have hA : MeasurableSet A := measurableSet_sub_sw s φ.hasCompactSupport.isCompact
  refine (ae_restrict_iff' hA).1 ?_
  have hcm : Measurable fun T : PlaneField => cis (T φ) :=
    Lib.N27_1Fin.cis_cont.measurable.comp (measurable_distOn_apply φ)
  let G : Wall → ℂ := fun W => charGaussian (W.datum s * mass φ) (greenCov (points (sw s W)) φ φ)
  let f : Wall → ℂ := fun W => ∫ h, cis (h φ) ∂lk p E W
  have hcc : Continuous fun q : ℝ × ℝ => charGaussian q.1 q.2 := by unfold charGaussian; fun_prop
  have hG : Measurable G := hcc.measurable.comp (((measurable_datum s).mul_const _).prodMk (measurable_green_sw s φ))
  have hGi : Integrable G ((jl p E).fst.restrict A) := by
    refine Integrable.of_bound hG.aestronglyMeasurable 1 ((ae_restrict_iff' hA).2 ?_)
    filter_upwards [ae_fst_valid hb p E] with W hW hWA
    refine norm_charGaussian_le _ ?_
    have h1 : tsupport (φ : ℂ → ℝ) ⊆ points (sw s W) := hWA
    rw [sw_eq hW] at h1 ⊢
    exact P209.var_nonneg hW h1
  have hfm : StronglyMeasurable f :=
    (hcm.comp (measurable_snd (α := Wall))).stronglyMeasurable.integral_kernel_prod_right' (κ := lk p E)
  have hfi : Integrable f ((jl p E).fst.restrict A) := Integrable.of_bound hfm.aestronglyMeasurable 1
    (ae_of_all _ fun W => by
      refine (norm_integral_le_of_norm_le_const (ae_of_all _ fun T => (Lib.N27_1Fin.norm_cis_one _).le)).trans ?_
      simp)
  refine Integrable.ae_eq_of_forall_setIntegral_eq f G hfi hGi fun B hB _ => ?_
  have hBA : MeasurableSet (B ∩ A) := hB.inter hA
  have hi : Integrable (fun x : Wall × PlaneField => cis (x.2 φ)) ((jl p E).fst ⊗ₘ lk p E) :=
    Integrable.of_bound (hcm.comp measurable_snd).aestronglyMeasurable 1
      (ae_of_all _ fun T => (Lib.N27_1Fin.norm_cis_one _).le)
  have h1 : ∫ W in B ∩ A, f W ∂(jl p E).fst = ∫ x in (B ∩ A) ×ˢ univ, cis (x.2 φ) ∂((jl p E).fst ⊗ₘ lk p E) := by
    rw [Measure.setIntegral_compProd hBA MeasurableSet.univ hi.integrableOn]
    simp only [Measure.restrict_univ]
    rfl
  have hpre : Prod.snd ⁻¹' (B ∩ A) ∩ Prod.snd ⁻¹' E = (Prod.snd ⁻¹' (B ∩ A ∩ E) : Set PalmSample) := rfl
  have h2 : ∫ x in (B ∩ A) ×ˢ univ, cis (x.2 φ) ∂((jl p E).fst ⊗ₘ lk p E) =
      ∫ x in Prod.snd ⁻¹' (B ∩ A ∩ E), cis (liftAtWall x.1.1 x.2 φ) ∂cam p := by
    rw [lk_joint, jl, setIntegral_map (f := fun x : Wall × PlaneField => cis (x.2 φ)) (hBA.prod MeasurableSet.univ)
      (hcm.comp measurable_snd).aestronglyMeasurable (aem_pair hb p).restrict]
    have e : (fun x : PalmSample => (x.2, liftAtWall x.1.1 x.2)) ⁻¹' ((B ∩ A) ×ˢ univ) = Prod.snd ⁻¹' (B ∩ A) := by
      ext x; simp
    rw [e, Measure.restrict_restrict (measurable_snd hBA), hpre]
  have hE' : MeasurableSet (B ∩ A ∩ E) := hBA.inter hE
  have h3 := P209.side_char hb p hE' ((measure_mono (preimage_mono inter_subset_right)).trans_lt hfin) (φ := φ) s
    fun W hW => (show tsupport (φ : ℂ → ℝ) ⊆ points (sw s W) from hW.1.2).trans (sw_le s W)
  have h4 : ∫ W in B ∩ A, G W ∂(jl p E).fst = ∫ x in Prod.snd ⁻¹' (B ∩ A ∩ E), G x.2 ∂cam p := by
    rw [jl_fst hb, setIntegral_map hBA hG.aestronglyMeasurable measurable_snd.aemeasurable,
      Measure.restrict_restrict (measurable_snd hBA), hpre]
  rw [Measure.restrict_restrict hB, h1, h2, h3, h4]
  refine setIntegral_congr_ae (measurable_snd hE') ?_
  filter_upwards [P209.ae_valid hb p] with x hx _
  show _ = charGaussian _ _
  rw [sw_eq hx.1]

/-- **The conditional law on one side.** -/
theorem side_law : ∀ᵐ W ∂(jl p E).fst, W.Valid ∧
    (lk p E W).map (restrictField (sideWindow W s)) = gffLaw (sideWindow W s) fun _ => W.datum s := by
  have h1 : ∀ᵐ W ∂(jl p E).fst, ∀ F : Finset (ℕ × ℕ), ∀ j : ℕ × ℕ,
      tsupport (testIncl (fb F) ⊤ (distGen (fb F) j) : ℂ → ℝ) ⊆ points (sw s W) →
      ∫ h, cis (h (testIncl (fb F) ⊤ (distGen (fb F) j))) ∂lk p E W =
        charGaussian (W.datum s * mass (testIncl (fb F) ⊤ (distGen (fb F) j)))
          (greenCov (points (sw s W)) (testIncl (fb F) ⊤ (distGen (fb F) j)) (testIncl (fb F) ⊤ (distGen (fb F) j))) :=
    ae_all_iff.2 fun F => ae_all_iff.2 fun j => side_one hb p hE hfin s _
  filter_upwards [h1, ae_fst_valid hb p E] with W h2 hW
  refine ⟨hW, ?_⟩
  rw [sw_eq hW] at h2
  set V := sideWindow W s with hV
  have hVa : ZBAdmissible V := P209.sideWindow_adm hW s
  refine Lib.N27_1Fin.map_eq_gff hVa (locInt_const _ _) (Lib.N26_1Fin.gff_of_char hVa (locInt_const _ _)
    (Lib.N2_3R.measurable_restrictField le_top) fun φ => ?_)
  obtain ⟨F, hF, hFV⟩ := exists_fb φ.hasCompactSupport.isCompact V.isOpen φ.tsupport_subset
  have hle : fb F ≤ V := (fb_sub_kb F).trans hFV
  let φ' : Test (fb F) := ⟨φ, φ.contDiff, φ.hasCompactSupport, hF⟩
  obtain ⟨j, hj⟩ := Lib.N27_1Fin.exists_seq_test φ'
  let ψ : ℕ → Test V := fun i => testIncl (fb F) V (distGen (fb F) (j i))
  have hψ : Tendsto ψ atTop (𝓝 φ) := by
    have h3 := ((testIncl (fb F) V).continuous.tendsto φ').comp hj
    have e : testIncl (fb F) V φ' = φ := TestFunction.ext fun z => by rw [coe_testIncl hle]; rfl
    rwa [e] at h3
  have hco : ∀ i, (testIncl (fb F) ⊤ (distGen (fb F) (j i)) : ℂ → ℝ) = ψ i := fun i => by
    rw [coe_testIncl le_top, coe_testIncl hle]
  have hev : ∀ i, testIncl (fb F) ⊤ (distGen (fb F) (j i)) = testIncl V ⊤ (ψ i) := fun i => TestFunction.ext fun z => by
    rw [hco, coe_testIncl le_top]
  have h4 : ∀ i, ∫ h, cis (h (testIncl V ⊤ (ψ i))) ∂lk p E W =
      charGaussian (∫ z, W.datum s * ψ i z) (greenCov (points V) (ψ i) (ψ i)) := fun i => by
    have h5 := h2 F (j i) (by rw [hco]; exact (ψ i).tsupport_subset)
    rw [← hev, h5, integral_const_mul]
    unfold mass
    rw [hco]
  have h5 := Lib.N27_1Fin.tendsto_cov (A := V) hVa le_rfl hψ
  have h6 : Tendsto (fun i => ∫ z, W.datum s * ψ i z) atTop (𝓝 (∫ z, W.datum s * φ z)) := by
    simp only [← Lib.N25_2.regular_apply (locInt_const (W.datum s) (points V))]
    exact ((regular V fun _ => W.datum s).continuous.tendsto φ).comp hψ
  have hcc : Continuous fun q : ℝ × ℝ => charGaussian q.1 q.2 := by unfold charGaussian; fun_prop
  have h7 := (hcc.tendsto _).comp (h6.prodMk_nhds h5)
  have hφ : ∀ h : PlaneField, restrictField V h φ = h (testIncl V ⊤ φ) := fun h => by
    rw [Lib.N25_2.restrictField_eq le_top]; rfl
  simp only [hφ]
  have h8 : Tendsto (fun i => ∫ h, cis (h (testIncl V ⊤ (ψ i))) ∂lk p E W) atTop
      (𝓝 (∫ h, cis (h (testIncl V ⊤ φ)) ∂lk p E W)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ)) (fun k => ?_)
      (integrable_const _) (fun k => ae_of_all _ fun h => (Lib.N27_1Fin.norm_cis_one _).le) (ae_of_all _ fun T => ?_)
    · exact (Lib.N27_1Fin.cis_cont.measurable.comp (measurable_distOn_apply _)).aestronglyMeasurable
    · exact (Lib.N27_1Fin.cis_cont.tendsto _).comp ((T.continuous.tendsto _).comp
        (((testIncl V ⊤).continuous.tendsto φ).comp hψ))
  exact tendsto_nhds_unique h8 (h7.congr fun i => (h4 i).symm)
end one

/-- It suffices to argue over sets of walls of finite mass. -/
theorem ae_cam_of (hb : U6_1b) (p : Bool) {R : PalmSample → Prop}
    (h : ∀ E : Set Wall, MeasurableSet E → cam p (Prod.snd ⁻¹' E) < ∞ → ∀ᵐ x ∂(cam p).restrict (Prod.snd ⁻¹' E), R x) :
    ∀ᵐ x ∂cam p, R x := by
  have hs : SigmaFinite ((cam p).map Prod.snd) := (hb p).1.2.2.2.2.2.2.2.2.2
  have hu : ⋃ k, (Prod.snd ⁻¹' spanningSets ((cam p).map Prod.snd) k : Set PalmSample) = univ := by
    rw [← preimage_iUnion, iUnion_spanningSets, preimage_univ]
  rw [← Measure.restrict_univ (μ := cam p), ← hu]
  refine (ae_restrict_iUnion_iff _ _).2 fun k => h _ (measurableSet_spanningSets _ k) ?_
  rw [← Measure.map_apply measurable_snd (measurableSet_spanningSets _ k)]
  exact measure_spanningSets_lt_top _ k

end CriticalFK.P202
