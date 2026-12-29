import CriticalFK.P54CylinderBase
import CriticalFK.P47Normalization
import CriticalFK.P11SampleFacts

/-! Full support survives cylinder normalization and three fresh area marks. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical

namespace CriticalFK.P54
open S01

theorem criticalTotal_positiveFinite_of (h : S01.P2_6) :
    ∀ᵐ ω ∂shapeLaw, positiveFinite (criticalTotal ω) := by
  filter_upwards [normalizedCylinderArea_probability_of h] with ω hω
  have he : normalizedCylinderArea ω univ = 1 := hω.measure_univ
  have hzero : criticalTotal ω ≠ 0 := by
    intro hz
    have hm : criticalCylinderMeasure ω = 0 := Measure.measure_univ_eq_zero.mp hz
    simp [normalizedCylinderArea, hm] at he
  have htop : criticalTotal ω ≠ ⊤ := by
    intro ht
    simp [normalizedCylinderArea, ht] at he
  exact ⟨pos_iff_ne_zero.mpr hzero, lt_top_iff_ne_top.mpr htop⟩

theorem normalizedCylinderArea_good_of (h : S01.P2_6) (hl : S01.L2_2) :
    ∀ᵐ ω ∂shapeLaw, GoodChaos deletedPlane (normalizedCylinderArea ω) := by
  filter_upwards [cylinder_measure_good hl, criticalTotal_positiveFinite_of h] with ω hg hp
  exact P47.goodChaos_smul hg
    ⟨ENNReal.inv_pos.mpr hp.2.ne, ENNReal.inv_lt_top.mpr hp.1⟩

theorem map_pt_full_support {μ : Measure ℂ} (h : GoodChaos deletedPlane μ) :
    ∀ U : Set ST2.Sphere, IsOpen U → U.Nonempty → 0 < μ.map pt U := by
  intro U hU hne
  have ho : IsOpen (pt ⁻¹' U) := hU.preimage OnePoint.continuous_coe
  have hn : (pt ⁻¹' U).Nonempty := by
    obtain ⟨x, hz, ⟨z, rfl⟩⟩ := OnePoint.denseRange_coe.inter_open_nonempty U hU hne
    exact ⟨z, hz⟩
  have hd : Dense (points deletedPlane) := by
    have he : points deletedPlane = ({0} : Set ℂ)ᶜ := by
      ext z
      exact MoT.S08K.mem_del
    rw [he]
    exact dense_compl_singleton 0
  have hi := hd.inter_open_nonempty (pt ⁻¹' U) ho hn
  have hp := h.2.2 (points deletedPlane ∩ pt ⁻¹' U)
    (deletedPlane.isOpen.inter ho) inter_subset_left (by simpa only [inter_comm] using hi)
  rw [Measure.map_apply P49.measurable_pt hU.measurableSet]
  exact hp.trans_le (measure_mono inter_subset_right)

theorem map_homeomorph_full_support {μ : Measure ST2.Sphere}
    (h : ∀ U : Set ST2.Sphere, IsOpen U → U.Nonempty → 0 < μ U)
    (f : ST2.Sphere ≃ₜ ST2.Sphere) :
    ∀ U : Set ST2.Sphere, IsOpen U → U.Nonempty → 0 < μ.map f U := by
  intro U hU hne
  rw [Measure.map_apply f.continuous.measurable hU.measurableSet]
  exact h _ (hU.preimage f.continuous) (f.surjective.nonempty_preimage.mpr hne)

theorem tripleSampleLaw_fst (h : S01.P2_6) : tripleSampleLaw.map Prod.fst = shapeLaw := by
  ext E hE
  rw [Measure.map_apply measurable_fst hE, tripleSampleLaw,
    Measure.bind_apply (measurable_fst hE) cylinderTripleKernel_measurable.aemeasurable]
  calc
    _ = ∫⁻ ω, E.indicator (fun _ => (1 : ℝ≥0∞)) ω ∂shapeLaw := by
      apply lintegral_congr_ae
      filter_upwards [normalizedCylinderArea_probability_of h] with ω hp
      haveI : IsProbabilityMeasure ((normalizedCylinderArea ω).map pt) :=
        (Measure.isProbabilityMeasure_map_iff P49.measurable_pt.aemeasurable).2 hp
      haveI := P49.threeAreaMarks_probability ((normalizedCylinderArea ω).map pt)
      rw [Measure.map_apply measurable_prodMk_left (measurable_fst hE)]
      by_cases hω : ω ∈ E <;> simp [hω, Set.preimage, Set.indicator]
    _ = _ := by simp only [lintegral_indicator hE, lintegral_one, Measure.restrict_apply_univ]

theorem tripleSampleLaw_ae_shape (h : S01.P2_6) {R : ShapeSample → Prop}
    (hr : ∀ᵐ ω ∂shapeLaw, R ω) : ∀ᵐ x ∂tripleSampleLaw, R x.1 := by
  rw [← tripleSampleLaw_fst h] at hr
  exact ae_of_ae_map measurable_fst.aemeasurable hr

theorem full_support_iff_basis (μ : Measure ST2.Sphere) :
    (∀ U : Set ST2.Sphere, IsOpen U → U.Nonempty → 0 < μ U) ↔
      ∀ U : TopologicalSpace.countableBasis ST2.Sphere, U.val.Nonempty → 0 < μ U.val := by
  constructor
  · intro h U
    exact h U.val (TopologicalSpace.isBasis_countableBasis _ |>.isOpen U.property)
  · intro h U hU ⟨x, hx⟩
    obtain ⟨V, hV, hxV, hVU⟩ :=
      (TopologicalSpace.isBasis_countableBasis ST2.Sphere).exists_subset_of_mem_open hx hU
    exact (h ⟨V, hV⟩ ⟨x, hxV⟩).trans_le (measure_mono hVU)

theorem measurableSet_state_full_support :
    MeasurableSet {s : ST2.State | ∀ U : Set ST2.Sphere,
      IsOpen U → U.Nonempty → 0 < (s.2 : Measure ST2.Sphere) U} := by
  simp_rw [full_support_iff_basis, setOf_forall]
  apply MeasurableSet.iInter
  intro U
  apply MeasurableSet.iInter
  intro _
  exact measurableSet_lt measurable_const
    ((Measure.measurable_coe ((TopologicalSpace.isBasis_countableBasis _).isOpen
      U.property).measurableSet).comp P49.state_area_measurable)

theorem critical_full_support_of (h : S01.P2_6) (hl : S01.L2_2) :
    ∀ᵐ s ∂(ST2.Pcrit : Measure ST2.State),
      ∀ U : Set ST2.Sphere, IsOpen U → U.Nonempty → 0 < (s.2 : Measure ST2.Sphere) U := by
  rw [← h.2.2.2.2.1]
  haveI := h.2.1
  apply (ae_map_iff h.2.2.1 measurableSet_state_full_support).2
  filter_upwards [tripleSampleLaw_ae_shape h (normalizedCylinderArea_good_of h hl),
    tripleSampleLaw_ae_shape h (criticalCylinderState_area_of_limit h)] with x hx ha
  change ∀ U : Set ST2.Sphere, IsOpen U → U.Nonempty →
    0 < ((ST2.resampledState (criticalCylinderState x.1) x.2).2 : Measure ST2.Sphere) U
  rw [P49.resampledState_area, ha]
  exact map_homeomorph_full_support (map_pt_full_support hx) _

end CriticalFK.P54
