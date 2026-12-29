import CriticalFK.P54Resampling
import CriticalFK.P53PinnedLaws
import CriticalFK.P53Covariance
import CriticalFK.P47LocalGood
import MoT.S08KC
import CriticalFK.P49StateMeasurable
import CriticalFK.P43LateralBasic
import CriticalFK.P51Sampling

/-! Cylinder facts needed for the three-fresh-mark construction. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical

namespace CriticalFK.P54
open S01

theorem wholePlane_localAC : LocalAC ⊤ wholePlaneLaw := by
  obtain ⟨ρ, hρ⟩ := P40.exists_pin ⊤ ⟨0, mem_univ _⟩
  refine ⟨fun _ : ℕ => ⊤, fun _ => ρ, ?_, fun _ _ => ?_⟩
  · ext z
    constructor
    · intro _
      exact mem_iUnion.mpr ⟨0, mem_univ z⟩
    · intro _
      exact mem_univ z
  · exact ⟨⟨le_rfl, hρ, Measure.AbsolutelyContinuous.rfl⟩,
    P40.measurable_pin_restrict le_rfl ρ⟩

/-- The permitted local-limit input already contains the reference conclusions
needed by the continuous-weight cylinder lemmas. -/
theorem reference_limits_of_local (h : S01.L2_2) : S01.E2_1 := by
  have H := h ⊤ wholePlaneLaw P53.wholePlane_probability wholePlane_localAC
  refine ⟨⟨P53.chaosSubsequence_strictMono, ?_⟩, ?_⟩
  · filter_upwards [H.1.2.1] with f hf
    exact ⟨criticalChaos f, P53.criticalChaos_limit_of_good hf⟩
  · intro z r hr
    have HD := (h _ _ (P53.disk_probability z hr) (P53.disk_localAC z hr)).1
    exact ⟨HD.1, HD.2.1, HD.2.2.1, HD.2.2.2.1⟩

theorem continuousOn_lognorm :
    ContinuousOn (fun z : ℂ => Real.log ‖z‖) (points deletedPlane) :=
  continuous_norm.continuousOn.log fun _ hz =>
    norm_ne_zero_iff.mpr (MoT.S08K.mem_del.1 hz)

theorem lateralField_locGFF : MoT.Anc.LocGFF deletedPlane (shapeLaw.map lateralField) := by
  have he : shapeLaw.map (fun ω : ShapeSample => ω.2.2) = lateralLaw := by
    change (vectorWiener.prod (vectorWiener.prod lateralLaw)).map (Prod.snd ∘ Prod.snd) = _
    rw [← Measure.map_map measurable_snd measurable_snd,
      Measure.map_snd_prod, measure_univ, one_smul,
      Measure.map_snd_prod, measure_univ, one_smul]
  have he' : shapeLaw.map lateralField = lateralLaw.map (restrictField deletedPlane) := by
    rw [← he, Measure.map_map (Lib.N2_3R.measurable_restrictField le_top) measurable_snd.snd]
    rfl
  rw [he']
  exact MoT.S08K.lat_loc

theorem charged_lateral_locGFF (q : ℝ) :
    MoT.Anc.LocGFF deletedPlane
      (shapeLaw.map (fun ω => chargedCylinder q (lateralField ω))) := by
  have he (h : CylinderField) : chargedCylinder q h =
      h + regular deletedPlane (fun z => -(q * Real.log ‖z‖)) := by
    rw [chargedCylinder, sub_eq_add_neg,
      MoT.S03S2.reg_neg (g := fun z : ℂ => q * Real.log ‖z‖)
        (MoT.S03S2.loc_cont (continuousOn_const.mul continuousOn_lognorm))]
  simp only [he]
  exact MoT.S03S2.locGFF_add'
    (((Lib.N2_3R.measurable_restrictField le_top).comp measurable_snd.snd).aemeasurable)
    (fun _ => measurable_const) (fun _ => (continuousOn_const.mul continuousOn_lognorm).neg)
    lateralField_locGFF

theorem lateral_criticalGood (h : S01.L2_2) :
    ∀ᵐ ω ∂shapeLaw, P47.CriticalGood (chargedCylinder 2 (lateralField ω)) := by
  have hm : Measurable (fun ω => chargedCylinder 2 (lateralField ω)) := by
    apply LQGMetric.measurable_distOn_iff.mpr
    intro φ
    exact (((LQGMetric.measurable_distOn_apply φ).comp
      ((Lib.N2_3R.measurable_restrictField le_top).comp measurable_snd.snd))).sub_const _
  exact ae_of_ae_map hm.aemeasurable
    (P47.criticalGood_locGFF (reference_limits_of_local h) (charged_lateral_locGFF 2))

theorem cylinder_measure_good (h : S01.L2_2) :
    ∀ᵐ ω ∂shapeLaw, GoodChaos deletedPlane (criticalCylinderMeasure ω) := by
  filter_upwards [lateral_criticalGood h,
    P49.radialDeficit_good] with ω hg hr
  exact P47.goodChaos_withDensity hg.2.1
    ((continuousOn_const.mul ((hr 0).1.comp_continuousOn
      continuousOn_lognorm)).rexp) (fun _ _ => Real.exp_pos _)

theorem critical_round_rep :
    ∀ᵐ ω ∂shapeLaw, RoundCylinderRep 2 (criticalCylinderField ω)
      (criticalCylinderState ω).1 := by
  have hlat := (Measure.quasiMeasurePreserving_snd
    (μ := vectorWiener) (ν := vectorWiener.prod lateralLaw)).ae
    ((Measure.quasiMeasurePreserving_snd (μ := vectorWiener) (ν := lateralLaw)).ae
      P43.lateral_represents)
  filter_upwards [P49.radialDeficit_good, hlat] with ω hr hl
  exact P49.roundCylinderScalar_spec _ _ (P49.round_rep_exists hr hl 0 2 _)

theorem criticalCylinderState_aemeasurable :
    AEMeasurable criticalCylinderState shapeLaw :=
  P11.aemeasurable_state_pair
    ((P49.measurable_roundCylinderScalar 2).comp
      (P47.measurable_criticalCylinderField P51.measurable_lateralCritical)).aemeasurable
    ((Measure.measurable_map pt P49.measurable_pt).comp
      P51.measurable_normalizedCylinderArea).aemeasurable

theorem cylinderTripleKernel_measurable :
    Measurable (fun ω : ShapeSample =>
      (ST2.threeAreaMarks ((normalizedCylinderArea ω).map pt)).map (fun p => (ω, p))) := by
  let κ : Kernel ShapeSample ℂ :=
    ⟨normalizedCylinderArea, P51.measurable_normalizedCylinderArea⟩
  letI : IsFiniteKernel κ := ⟨1, ENNReal.one_lt_top,
    fun ω => P51.normalizedCylinderArea_le_one ω⟩
  let τ := ((κ.map pt) ×ₖ ((κ.map pt) ×ₖ (κ.map pt))).map
    (fun p => ![p.1, p.2.1, p.2.2])
  have hm := ((Kernel.deterministic (id : ShapeSample → ShapeSample) measurable_id) ×ₖ τ).measurable
  convert hm using 1
  funext ω
  rw [Kernel.prod_apply, Kernel.deterministic_apply, Measure.dirac_prod]
  congr 1
  simp only [τ, Kernel.map_apply _ P11.measurable_triple, Kernel.prod_apply,
    Kernel.map_apply _ P49.measurable_pt]
  rfl

theorem cylinderTripleKernel_mass (ω : ShapeSample) :
    ((ST2.threeAreaMarks ((normalizedCylinderArea ω).map pt)).map (fun p => (ω, p))) univ =
      normalizedCylinderArea ω univ := by
  haveI := P49.normalizedCylinderArea_finite ω
  rcases eq_zero_or_isProbabilityMeasure (normalizedCylinderArea ω) with he | hp
  · simp [he, ST2.threeAreaMarks]
  · letI := hp
    haveI : IsProbabilityMeasure ((normalizedCylinderArea ω).map pt) :=
      (Measure.isProbabilityMeasure_map_iff P49.measurable_pt.aemeasurable).2 hp
    haveI := P49.threeAreaMarks_probability ((normalizedCylinderArea ω).map pt)
    rw [Measure.map_apply measurable_prodMk_left MeasurableSet.univ, preimage_univ]
    simp

/-- Probability of the three-sample law excludes every normalization fallback
on a set of positive shape probability. -/
theorem normalizedCylinderArea_probability_of (h : S01.P2_6) :
    ∀ᵐ ω ∂shapeLaw, IsProbabilityMeasure (normalizedCylinderArea ω) := by
  haveI := h.2.1
  have hi : (∫⁻ ω, normalizedCylinderArea ω univ ∂shapeLaw) = 1 := by
    have he : tripleSampleLaw univ = 1 := measure_univ
    rw [tripleSampleLaw,
      Measure.bind_apply MeasurableSet.univ cylinderTripleKernel_measurable.aemeasurable] at he
    simpa only [cylinderTripleKernel_mass] using he
  have hae : (fun ω => normalizedCylinderArea ω univ) =ᵐ[shapeLaw] fun _ => 1 := by
    apply ae_eq_of_ae_le_of_lintegral_le
      (Eventually.of_forall P51.normalizedCylinderArea_le_one)
      (by rw [hi]; exact ENNReal.one_ne_top) aemeasurable_const
    simp [hi]
  filter_upwards [hae] with ω hω
  exact ⟨hω⟩

theorem criticalCylinderState_area_of_limit (h : S01.P2_6) :
    ∀ᵐ ω ∂shapeLaw,
      ((criticalCylinderState ω).2 : Measure ST2.Sphere) =
        (normalizedCylinderArea ω).map pt := by
  filter_upwards [normalizedCylinderArea_probability_of h] with ω hω
  apply P49.probabilityVersion_exact
  exact (Measure.isProbabilityMeasure_map_iff P49.measurable_pt.aemeasurable).2 hω

end CriticalFK.P54
