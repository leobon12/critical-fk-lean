import CriticalFK.P54PathwiseCharts
import CriticalFK.P54CylinderGood

/-! Identification of the area in the end-and-one-sample coordinates. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P54
open S01 MoT.S03S2

theorem confOnto_mul_deleted {x : ℂ} (hx : x ≠ 0) :
    MoT.ConfOnto (fun z => x * z) deletedPlane deletedPlane := by
  refine ⟨(conf_mul_deleted hx).diff, ⟨(conf_mul_deleted hx).maps,
    (mul_right_injective₀ hx).injOn, ?_⟩⟩
  intro z hz
  exact ⟨x⁻¹ * z, (P50.mem_deleted _).mpr
    (mul_ne_zero (inv_ne_zero hx) ((P50.mem_deleted _).mp hz)), by simp [hx]⟩

theorem criticalChaos_mul {x : ℂ} (hx : x ≠ 0) {h : CylinderField}
    (H : P47.CriticalGood h) :
    criticalChaos (MoT.chg 2 deletedPlane (fun z => x * z) h) =
      (criticalChaos h).map (fun z => x⁻¹ * z) := by
  have he := congrArg (fun μ : Measure ℂ => μ.map (fun z => x⁻¹ * z))
    (criticalChaos_chart (confOnto_mul_deleted hx) H)
  rw [Measure.map_map (show Measurable (fun z : ℂ => x⁻¹ * z) from measurable_const.mul measurable_id)
    (show Measurable (fun z : ℂ => x * z) from measurable_const.mul measurable_id)] at he
  have hid : (fun z : ℂ => x⁻¹ * (x * z)) = id := by
    funext z
    simp [hx]
  rw [show (fun z : ℂ => x⁻¹ * z) ∘ (fun z => x * z) = id from hid,
    Measure.map_id] at he
  exact he

theorem normalizing_end_inverse_pt {x : ℂ} (hx : x ≠ 0) (z : ℂ) :
    (ST2.normalizingMap ![pt 0, pt x, pole]).symm (pt z) = pt (x⁻¹ * z) := by
  apply (ST2.normalizingMap ![pt 0, pt x, pole]).injective
  rw [Homeomorph.apply_symm_apply, normalizing_end_pt hx]
  simp [hx]

theorem map_mul_no_atoms {μ : Measure ℂ} (hμ : ∀ z, μ {z} = 0)
    {x : ℂ} (hx : x ≠ 0) : ∀ z, μ.map (fun w => x * w) {z} = 0 := by
  intro z
  rw [Measure.map_apply (show Measurable (fun w : ℂ => x * w) from
    measurable_const.mul measurable_id) (measurableSet_singleton z)]
  have he : (fun w => x * w) ⁻¹' {z} = {x⁻¹ * z} := by
    ext w
    simp only [mem_preimage, mem_singleton_iff]
    constructor
    · intro h
      rw [← h, ← mul_assoc, inv_mul_cancel₀ hx, one_mul]
    · intro h
      rw [h, ← mul_assoc, mul_inv_cancel₀ hx, one_mul]
  rw [he, hμ]

theorem sampledWindow_points : points sampledPlaneWindow = ({0, 1} : Set ℂ)ᶜ :=
  (isClosed_singleton.union isClosed_singleton).isOpen_compl.interior_eq

theorem restrict_sampledWindow_of_no_atoms {μ : Measure ℂ}
    (hμ : ∀ z, μ {z} = 0) : μ.restrict (points sampledPlaneWindow) = μ := by
  apply Measure.restrict_eq_self_of_ae_mem
  rw [sampledWindow_points]
  exact measure_eq_zero_iff_ae_notMem.mp (measure_union_null (hμ 0) (hμ 1))

theorem endMarked_area_pathwise {ω : ShapeSample} {x : ℂ} (hx : x ≠ 0)
    (hr : RoundCylinderRep 2 (criticalCylinderField ω) (criticalCylinderState ω).1)
    (hg : P47.CriticalGood (chargedCylinder 2 (criticalCylinderField ω)))
    (ha : criticalChaos (chargedCylinder 2 (criticalCylinderField ω)) = normalizedCylinderArea ω)
    (hp : IsProbabilityMeasure (normalizedCylinderArea ω))
    (hs : ((criticalCylinderState ω).2 : Measure ST2.Sphere) =
      (normalizedCylinderArea ω).map pt) :
    (criticalChaos (restrictField sampledPlaneWindow
      (ST2.localField 2 (endMarkedState (ω, pt x)).1))).map pt =
      ((endMarkedState (ω, pt x)).2 : Measure ST2.Sphere) := by
  have hc := criticalChaos_mul hx hg
  rw [ha] at hc
  have hn : criticalChaos (MoT.chg 2 deletedPlane (fun z => x * z)
      (chargedCylinder 2 (criticalCylinderField ω))) ≠ 0 := by
    rw [hc]
    letI := hp
    haveI : IsProbabilityMeasure ((normalizedCylinderArea ω).map (fun z => x⁻¹ * z)) :=
      (Measure.isProbabilityMeasure_map_iff
        (measurable_const.mul measurable_id).aemeasurable).mpr hp
    exact MeasureTheory.IsProbabilityMeasure.ne_zero _
  rw [← rest_rest sampledWindow_le_deleted le_top, endMarked_localField hx hr,
    criticalChaos_restrict_nonzero sampledWindow_le_deleted hn, hc,
    restrict_sampledWindow_of_no_atoms (map_mul_no_atoms (ha ▸ hg.2.1.2.1) (inv_ne_zero hx)),
    Measure.map_map P49.measurable_pt
      (show Measurable (fun w : ℂ => x⁻¹ * w) from measurable_const.mul measurable_id)]
  rw [endMarkedState, P49.resampledState_area, hs,
    Measure.map_map (ST2.normalizingMap ![pt 0, pt x, pole]).symm.continuous.measurable
      P49.measurable_pt]
  congr 1
  funext z
  exact (normalizing_end_inverse_pt hx z).symm

def puncturedArea (H : ST2.HMinusOne) : Measure ST2.Sphere :=
  (criticalChaos (restrictField sampledPlaneWindow (ST2.localField 2 H))).map pt

theorem measurable_puncturedArea : Measurable puncturedArea :=
  (Measure.measurable_map pt P49.measurable_pt).comp
    ((P53.measurable_criticalChaos _).comp
      ((Lib.N2_3R.measurable_restrictField le_top).comp (P11.measurable_localField 2)))

theorem planeSample_state_law (hends : S01.P2_6_ends) :
    planeSampleLaw.map (fun p => endMarkedState (p.1, pt p.2)) =
      (ST2.Pcrit : Measure ST2.State) := by
  rw [← hends.2.2.2, ← planeSampleLaw_map_sphere]
  exact ((planeSampleLaw_map_sphere.symm ▸ hends.2.1).map_map_of_aemeasurable
    (measurable_fst.prodMk (P49.measurable_pt.comp measurable_snd)).aemeasurable).symm

theorem puncturedArea_equals_nu (h26 : S01.P2_6) (hends : S01.P2_6_ends)
    (h22 : S01.L2_2) (hc : S01.U2_5_DerivativeCylinder) :
    ∀ᵐ s ∂(ST2.Pcrit : Measure ST2.State), puncturedArea s.1 = (s.2 : Measure ST2.Sphere) := by
  letI : StandardBorelSpace PlaneField := LQGMetric.standardBorelSpace_distOn ⊤
  letI : PolishSpace MoT.HalfPath := LQGMetric.polishSpace_continuousMap _ _
  letI : MetricSpace ST2.Sphere := Lib.CurveBorel.sphMetric
  letI : SecondCountableTopology ST2.Sphere := Lib.CurveBorel.sph_secondCountable
  letI : MetricSpace ST2.SphereProbability := TopologicalSpace.metrizableSpaceMetric _
  letI : CompleteSpace ST2.SphereProbability := complete_of_compact
  letI : BorelSpace ST2.State := ⟨rfl⟩
  have hs : AEMeasurable (fun p : ShapeSample × ℂ => endMarkedState (p.1, pt p.2))
      planeSampleLaw :=
    (planeSampleLaw_map_sphere.symm ▸ hends.2.1).comp_measurable
      (measurable_fst.prodMk (P49.measurable_pt.comp measurable_snd))
  letI : IsProbabilityMeasure planeSampleLaw :=
    (Measure.isProbabilityMeasure_map_iff hs).mp (by rw [planeSample_state_law hends]; infer_instance)
  rw [← planeSample_state_law hends]
  apply MoT.S15O3.ae_map_law hs
  filter_upwards [planeSampleLaw_nonzero h26 h22,
    planeSampleLaw_ae_shape h26 critical_round_rep,
    planeSampleLaw_ae_shape h26 (criticalCylinder_criticalGood h22),
    planeSampleLaw_ae_shape h26 hc.1,
    planeSampleLaw_ae_shape h26 (normalizedCylinderArea_probability_of h26),
    planeSampleLaw_ae_shape h26 (criticalCylinderState_area_of_limit h26)] with p hx hr hg ha hp hs
  exact endMarked_area_pathwise hx hr hg ha hp hs

end CriticalFK.P54
