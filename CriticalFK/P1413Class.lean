import CriticalFK.P355
import CriticalFK.P35SlabClass
import Mathlib.Geometry.Manifold.PartitionOfUnity
import CriticalFK.P54SampleLocal
import CriticalFK.P546Chart
import CriticalFK.P02ACBridge

/-! P1413: on a patch V whose closure is a compact subset of the plane without 0 and 1, the ordinary field with a free
height is quasi-invariant under smooth changes with compact support away from 0, and the field of an ordinary
extraction is absolutely continuous with respect to it. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1413
open MoT.S03S2

theorem dirichlet_of_smooth {U : Window} {g : ℂ → ℝ} (hg : S16.smoothInteriorShift U g) : S16.DirichletShift U g := by
  have h0 : S16.shiftEnergy (fun z => g z - g z) = 0 := by
    have e : (fun z => g z - g z) = fun _ => (0 : ℝ) := by funext z; simp
    rw [e]; simp [S16.shiftEnergy]
  refine ⟨hg.1.continuous.measurable, P355.memLp_smooth hg, (subset_tsupport g).trans hg.2.2,
    fun _ => g, fun _ => hg, by simp, cauchySeq_const _, fun ε hε => ?_⟩
  exact Eventually.of_forall fun _ => Eventually.of_forall fun _ => by rw [h0]; exact hε

/-- The change of a field on V by a function. -/
def bump (V : Window) (g : ℂ → ℝ) (k : Fld V) : Fld V := k + regular V g

theorem measurable_bump (V : Window) (g : ℂ → ℝ) : Measurable (bump V g) := Lib.N25_2.measurable_add_fld _

theorem gaussian_class : S14.SameFieldClass (gaussianReal 0 1) (volume : Measure ℝ) :=
  ⟨gaussianReal_absolutelyContinuous _ one_ne_zero, gaussianReal_absolutelyContinuous' _ one_ne_zero⟩

theorem bump_ac {V U : Window} (ρ : Test V) (hK : IsCompact (closure (points V)))
    (hV : closure (points V) ⊆ points deletedPlane) (hρ : (∫ z : ℂ, ρ z) = 1)
    (hUK : IsCompact (closure (points U))) (hU : closure (points U) ⊆ points deletedPlane)
    {g : ℂ → ℝ} (hg : S16.smoothInteriorShift U g) :
    (S15.ordinaryHeightLaw V ρ).map (bump V g) ≪ S15.ordinaryHeightLaw V ρ := by
  have hVD : V ≤ deletedPlane := subset_closure.trans hV
  obtain ⟨mR, -, hc⟩ := P35.slab_class _ _ gaussian_class gaussian_class V ρ hK hV hρ
  have h1 := (P355.max_shift gaussian_class gaussian_class hUK hU (dirichlet_of_smooth hg)).map mR
  rw [Measure.map_map mR (P355.measurable_shift g)] at h1
  have e : restrictField V ∘ S16.addCylinder g = bump V g ∘ restrictField (U := deletedPlane) V := by
    funext h
    change restrictField V (h + regular deletedPlane g) = restrictField V h + regular V g
    rw [rest_add hVD, rest_reg hVD (loc_cont hg.1.continuous.continuousOn)]
  rw [e, ← Measure.map_map (measurable_bump V g) mR] at h1
  exact (hc.2.map (measurable_bump V g)).trans (h1.trans hc.1)

theorem bump_neg {V : Window} {g : ℂ → ℝ} (hg : Continuous g) (k : Fld V) : bump V g (bump V (fun z => -g z) k) = k := by
  unfold bump
  rw [reg_neg (loc_cont hg.continuousOn)]
  refine fext fun φ => ?_
  change k φ + -(regular V g φ) + regular V g φ = k φ
  ring

/-- The other direction, from the change by -g. -/
theorem ac_bump {V U : Window} (ρ : Test V) (hK : IsCompact (closure (points V)))
    (hV : closure (points V) ⊆ points deletedPlane) (hρ : (∫ z : ℂ, ρ z) = 1)
    (hUK : IsCompact (closure (points U))) (hU : closure (points U) ⊆ points deletedPlane)
    {g : ℂ → ℝ} (hg : S16.smoothInteriorShift U g) :
    S15.ordinaryHeightLaw V ρ ≪ (S15.ordinaryHeightLaw V ρ).map (bump V g) := by
  have h := (bump_ac ρ hK hV hρ hUK hU (P355.smooth_neg hg)).map (measurable_bump V g)
  rw [Measure.map_map (measurable_bump V g) (measurable_bump V _)] at h
  have e : bump V g ∘ bump V (fun z => -g z) = id := funext fun k => bump_neg hg.1.continuous k
  rwa [e, Measure.map_id] at h

/-- The logarithm of the charge, cut off away from the patch. -/
theorem exists_log {V : Window} (hK : IsCompact (closure (points V))) (hV : closure (points V) ⊆ points deletedPlane) :
    ∃ (U : Window) (g : ℂ → ℝ), IsCompact (closure (points U)) ∧ closure (points U) ⊆ points deletedPlane ∧
      S16.smoothInteriorShift U g ∧ EqOn g (fun z => -(2 * Real.log ‖z‖)) (points V) := by
  obtain ⟨O, hO, hVO, hOD, hOK⟩ := exists_open_between_and_isCompact_closure hK deletedPlane.isOpen hV
  obtain ⟨χ, hχ, hχc, hχO, hχ1⟩ : ∃ χ : ℂ → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ O ∧
      ∀ z ∈ closure (points V), χ z = 1 := by
    obtain ⟨L, hL, hVL, hLO⟩ := exists_compact_between hK hO hVO
    obtain ⟨χ, h0, h1, -⟩ := exists_contMDiffMap_zero_one_of_isClosed (n := ⊤) (modelWithCornersSelf ℝ ℂ)
      (s := (interior L)ᶜ) (t := closure (points V)) isOpen_interior.isClosed_compl isClosed_closure
      (disjoint_compl_left_iff_subset.2 hVL)
    have hs : tsupport χ ⊆ L := closure_minimal (fun x hx => by
      by_contra hn
      exact hx (h0 fun hi => hn (interior_subset hi))) hL.isClosed
    exact ⟨χ, χ.contMDiff.contDiff, hL.of_isClosed_subset (isClosed_tsupport _) hs, hs.trans hLO, fun z hz => h1 hz⟩
  refine ⟨⟨O, hO⟩, fun z => χ z * -(2 * Real.log ‖z‖), hOK, hOD, ⟨?_, hχc.mul_right, ?_⟩, fun z hz => ?_⟩
  · refine contDiff_iff_contDiffAt.2 fun z => ?_
    by_cases hz : z ∈ tsupport χ
    · have hz0 : z ≠ 0 := (P50.mem_deleted z).1 (hOD (subset_closure (hχO hz)))
      exact hχ.contDiffAt.mul (contDiffAt_const.mul ((contDiffAt_norm ℝ hz0).log (norm_ne_zero_iff.2 hz0))).neg
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hz] with y hy
      rw [image_eq_zero_of_notMem_tsupport hy, zero_mul]
  · exact (tsupport_mul_subset_left).trans hχO
  · change χ z * _ = _
    rw [hχ1 z (subset_closure hz), one_mul]

/-- The field of the critical sphere with its marks at 0, 1, ∞, on the patch: almost every height avoids a null set
of the ordinary field with a free height. -/
theorem state_free (h26 : S01.P2_6) (hends : S01.P2_6_ends) (h22 : S01.L2_2) (h28 : S01.L2_8) {V : Window}
    (ρ : Test V) (hK : IsCompact (closure (points V))) (hV : closure (points V) ⊆ points S01.sampledPlaneWindow)
    (hne : (points V).Nonempty) (hρ : (∫ z : ℂ, ρ z) = 1) {F : Set (Fld V)} (hF : MeasurableSet F)
    (h0 : S15.ordinaryHeightLaw V ρ F = 0) :
    ∀ᵐ s ∂(ST2.Pcrit : Measure ST2.State), restrictField V (ST2.localField 2 s.1) ∈ P35.freeNull F := by
  have hVS : V ≤ S01.sampledPlaneWindow := subset_closure.trans hV
  have hSD := P54.sampledWindow_le_deleted
  have hVD : V ≤ deletedPlane := hVS.trans hSD
  obtain ⟨U, g, hUK, hU, hg, hgV⟩ := exists_log hK (hV.trans hSD)
  let F' : Set (Fld V) := bump V g ⁻¹' F
  have hF' : MeasurableSet F' := measurable_bump V g hF
  have h1 : S15.ordinaryHeightLaw V ρ F' = 0 := by
    have := bump_ac ρ hK (hV.trans hSD) hρ hUK hU hg h0
    rwa [Measure.map_apply (measurable_bump V g) hF] at this
  have h2 := (P35.ordinary_free ρ hF').1 h1
  have h3 := (P54.normalized_translated_pinned_ac h28 P54.gaussian_translation_density
    (P54.translatedOneSampleLaw_nonzero h26 h22 _) hK hV ρ hρ hne).ae_le h2
  have mV : Measurable (restrictField (U := deletedPlane) V) := Lib.N2_3R.measurable_restrictField hVD
  have h4 := ae_of_ae_map ((P40.measurable_pin_restrict hVD ρ).comp P54.measurable_normalizedTranslatedField).aemeasurable h3
  have mB : MeasurableSet {h : Fld deletedPlane | restrictField V h ∈ P35.freeNull F'} :=
    mV (P35.measurableSet_freeNull hF')
  have h5 : ∀ᵐ h ∂(P54.planeSampleLaw.map P54.normalizedSampleField), restrictField V h ∈ P35.freeNull F' := by
    rw [← P54.translated_normalized_law h26 h22 P54.gaussian_translation_density]
    refine (ae_map_iff P54.measurable_normalizedTranslatedField.aemeasurable mB).2 (h4.mono fun p hp => ?_)
    exact (P35.pin_absorb ρ F' _).1 hp
  have h6 := ae_of_ae_map P54.measurable_normalizedSampleField.aemeasurable h5
  have mS : Measurable (restrictField (U := S01.sampledPlaneWindow) V) := Lib.N2_3R.measurable_restrictField hVS
  have h7 : ∀ᵐ k ∂S01.sampledPlaneLaw, restrictField V k ∈ P35.freeNull F := by
    rw [P54.chargedSample_law h26 h22 hends]
    have mC : Measurable fun p => restrictField S01.sampledPlaneWindow
        (S01.chargedCylinder 2 (P54.normalizedSampleField p)) := by
      simp only [P54.charged_restrict]
      exact (Lib.N25_2.measurable_add_fld _).comp
        ((Lib.N2_3R.measurable_restrictField hSD).comp P54.measurable_normalizedSampleField)
    refine (ae_map_iff mC.aemeasurable (mS (P35.measurableSet_freeNull hF))).2 (h6.mono fun p hp => ?_)
    have e : restrictField V (restrictField S01.sampledPlaneWindow (S01.chargedCylinder 2 (P54.normalizedSampleField p))) =
        bump V g (restrictField V (P54.normalizedSampleField p)) := by
      have hl : LocallyIntegrableOn (fun z : ℂ => -(2 * Real.log ‖z‖)) (points S01.sampledPlaneWindow) := by
        refine loc_cont ((continuousOn_const.mul ?_).neg)
        exact continuousOn_id.norm.log fun z hz => norm_ne_zero_iff.2 ((P50.mem_deleted z).1 (hSD hz))
      rw [P54.charged_restrict, rest_add hVS, rest_rest hVS hSD, rest_reg hVS hl]
      unfold bump
      rw [reg_congr hgV]
    change restrictField V _ ∈ P35.freeNull F
    rw [e]
    have hp' : ∀ᵐ c : ℝ, shift (restrictField V (P54.normalizedSampleField p)) c ∉ F' := hp
    refine hp'.mono fun c hc => ?_
    have : bump V g (shift (restrictField V (P54.normalizedSampleField p)) c) ∉ F := hc
    rwa [bump, P53.shift_add_field] at this
  have h8 := ae_of_ae_map (P54.measurable_stateField S01.sampledPlaneWindow).aemeasurable h7
  refine h8.mono fun s hs => ?_
  rwa [rest_rest hVS le_top] at hs

/-- The field of an ordinary extraction on the patch. -/
theorem ordinary_ac (h26 : S01.P2_6) (hends : S01.P2_6_ends) (h22 : S01.L2_2) (h28 : S01.L2_8) {V : Window}
    (ρ : Test V) (hK : IsCompact (closure (points V))) (hV : closure (points V) ⊆ points S01.sampledPlaneWindow)
    (hne : (points V).Nonempty) (hρ : (∫ z : ℂ, ρ z) = 1) {Ω : Type} [MeasurableSpace Ω] {x : I01.OrdinaryData Ω}
    (hx : I01.IsOrdinaryExtraction x) {p : Fld V → Prop} (hp : ∀ᵐ k ∂S15.ordinaryHeightLaw V ρ, p k) :
    ∀ᵐ ω ∂x.law, p (restrictField V (x.field ω)) := by
  obtain ⟨-, -, -, hl, hh, hac, -⟩ := hx
  set N := toMeasurable (S15.ordinaryHeightLaw V ρ) {k | ¬ p k} with hNdef
  have hN : MeasurableSet N := measurableSet_toMeasurable _ _
  have h0 : S15.ordinaryHeightLaw V ρ N = 0 := (measure_toMeasurable _).trans hp
  have hs := state_free h26 hends h22 h28 ρ hK hV hne hρ hN h0
  let S : S09.SphereMarked → Fld V := fun z => restrictField V (ST2.localField 2 (ST2.resampledState z.1.1.1 z.1.2).1)
  have mS : Measurable S := (P54.measurable_stateField V).comp
    (P46.measurable_resampledState.comp (measurable_fst.fst.fst.prodMk measurable_fst.snd))
  have mT : Measurable fun q : S09.SphereMarked × ℝ => shift (S q.1) q.2 :=
    Lib.N25_2.measurable_shiftMap.comp ((mS.comp measurable_fst).prodMk measurable_snd)
  have h1 : ∀ᵐ z ∂S09.sphereMarkedLaw, S z ∈ P35.freeNull N := by
    have hB : MeasurableSet {s : ST2.State | ¬ restrictField V (ST2.localField 2 s.1) ∈ P35.freeNull N} :=
      (P54.measurable_stateField V (P35.measurableSet_freeNull hN)).compl
    exact P546.marked_state_null hB hs
  have h2 : ∀ᵐ q ∂I01.ordinaryContinuumClass, shift (S q.1) q.2 ∉ N := by
    have := P192.marked_sfinite
    unfold I01.ordinaryContinuumClass
    refine (Measure.ae_prod_iff_ae_ae (mT hN.compl)).2 ?_
    refine (ae_restrict_of_ae h1).mono fun z hz => ?_
    exact (P35.ae_congr_class gaussian_class).2 hz
  have h3 := ae_of_ae_map (hl.prodMk hh).aemeasurable (hac.ae_le h2)
  filter_upwards [h3] with ω hω
  by_contra hc
  refine hω (subset_toMeasurable _ _ ?_)
  change ¬ p _
  have e : shift (S (x.limit ω)) (x.height ω) = restrictField V (x.field ω) := by
    rw [I01.OrdinaryData.field, P02.restrictField_shift_general le_top]; rfl
  rwa [e]

/-- The class itself is locally absolutely continuous in the sense of Definition 2.1. -/
theorem class_locallyAC {V : Window} (ρ : Test V) (hρ : (∫ z : ℂ, ρ z) = 1) :
    IsProbabilityMeasure (S15.ordinaryHeightLaw V ρ) ∧ P02.LocallyAC V (S15.ordinaryHeightLaw V ρ) id := by
  have mS : Measurable fun p : Fld V × ℝ => shift p.1 p.2 := Lib.N25_2.measurable_shiftMap
  have mr : Measurable fun h : PlaneField => S01.pin ρ (restrictField V h) := P40.measurable_pin_restrict le_top ρ
  have hw : IsProbabilityMeasure S01.wholePlaneLaw := by unfold S01.wholePlaneLaw; infer_instance
  have h0 : IsProbabilityMeasure (S01.pinnedReference V ρ) := (Measure.isProbabilityMeasure_map_iff mr.aemeasurable).2 hw
  have h1 : IsProbabilityMeasure (S15.ordinaryHeightLaw V ρ) :=
    (Measure.isProbabilityMeasure_map_iff mS.aemeasurable).2 inferInstance
  refine ⟨h1, (P02.LocalACBridge_of _ V id measurable_id).1 ?_⟩
  rw [Measure.map_id]
  have mp : Measurable (fun h : Fld V => S01.pin ρ (restrictField V h)) := P40.measurable_pin_restrict le_rfl ρ
  refine ⟨fun _ => V, fun _ => ρ, (iUnion_const _).symm, fun _ _ => ⟨⟨le_rfl, hρ, ?_⟩, mp⟩⟩
  refine Measure.AbsolutelyContinuous.mk fun F hF h => ?_
  rw [Measure.map_apply mp hF]
  refine (P35.ordinary_free ρ (mp hF)).2 ?_
  have h2 : ∀ᵐ k ∂S01.pinnedReference V ρ, k ∉ F := measure_eq_zero_iff_ae_notMem.1 h
  have h3 := ae_of_ae_map mr.aemeasurable h2
  refine (ae_map_iff mr.aemeasurable (P35.measurableSet_freeNull (mp hF))).2 (h3.mono fun h hh => ?_)
  refine ae_of_all _ fun c => ?_
  change S01.pin ρ (restrictField V (shift (S01.pin ρ (restrictField V h)) c)) ∉ F
  have e : S01.pin ρ (restrictField V (shift (S01.pin ρ (restrictField V h)) c)) = S01.pin ρ (restrictField V h) := by
    have := P54.pin_restrict_pin (le_refl V) ρ ρ hρ (restrictField V h)
    rw [P02.restrictField_shift_general le_rfl]
    exact (P02.centered_shift ρ hρ _ _).trans (this.trans (congrArg _ (rest_rest le_rfl le_top _)))
  rwa [e]

end CriticalFK.P1413
