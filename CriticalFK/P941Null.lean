import CriticalFK.P723Lateral
import CriticalFK.P848Area
import CriticalFK.P793Trace
import CriticalFK.P793Field
import CriticalFK.P793Cut
import CriticalFK.P760Rot
import CriticalFK.P46VInputs
import CriticalFK.P52NullSets
import CriticalFK.P38MeshBound
import CriticalFK.P201Loops

/-! P941, part 2: in the marked disk with independent nested CLE4 the loops have area 0. The disk turned by a uniform angle has a field which is locally a free
field (`E1_polar`), so fixed null sets have area 0; the law of the loops is invariant under rotations. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P941
open S49 P723
open ST3 (LoopCollection Loop Occurrence occurrenceLoop loopInterior)

theorem nullSets : S01.U2_5_NullSets := P52.U2_5_NullSets_of P46.compact_chart_local_limits
theorem nested : S43.NestedDisk := P38.NestedDisk_of P201.U6_1a_new

theorem spun_null (hE : E1_polar) {l : ℝ} (hl : 0 < l) {N : Set ℂ} (hN : MeasurableSet N) (h0 : volume N = 0) :
    ∀ᵐ h ∂spunLaw 2 l, S41.area 2 h N = 0 := by
  obtain ⟨hm, he⟩ := hE l hl
  rw [he]
  refine Measure.ae_smul_measure ?_ _
  have mS : MeasurableSet {h : PField | S41.area 2 h N = 0} := by
    simp only [P291.area_two]
    exact ((Measure.measurable_coe hN).comp (P53.measurable_criticalChaos pWin)) (measurableSet_singleton 0)
  refine (ae_map_iff hm mS).2 ?_
  have h1 : ∀ᵐ G ∂halfLat, P47.CriticalGood G ∧ S01.criticalChaos G N = 0 :=
    (P47.criticalGood_locGFF P94.E2_1_proved P848.loc_halfLat).and (P793.locGFF_null nullSets P848.loc_halfLat hN h0)
  have h2 : ∀ᵐ p ∂polarLaw, P47.CriticalGood p.2.1 ∧ S01.criticalChaos p.2.1 N = 0 :=
    (Measure.quasiMeasurePreserving_snd (μ := S01.vectorWiener.prod S01.vectorWiener) (ν := halfLat.prod (volume.restrict (Ioi (0 : ℝ))))).ae
      (Measure.quasiMeasurePreserving_fst.ae h1)
  have h3 : ∀ᵐ p ∂polarLaw, Continuous (deficit p.1) :=
    (Measure.quasiMeasurePreserving_fst (μ := pathsLaw) (ν := halfLat.prod (volume.restrict (Ioi (0 : ℝ))))).ae ae_deficit_cont
  filter_upwards [h2, h3] with p hp hc
  have cl : ContinuousOn (fun z : ℂ => Real.log ‖z‖) (points pWin) :=
    P52.continuousOn_lognorm.mono fun z hz => P616.mem_del.2 (P603.p_ne hz)
  have hu : ContinuousOn (fun u : ℂ => edgeValue l p.2.1 + p.2.2 - deficit p.1 (Real.log ‖u‖ + lastTime p.1 p.2.2) - 2 * Real.log ‖u‖) (points pWin) :=
    (continuousOn_const.sub (hc.comp_continuousOn (cl.add continuousOn_const))).sub (continuousOn_const.mul cl)
  rw [P291.area_two, polarDisk, P47.criticalChaos_eq (P47.sequenceLimit_add hp.1.1 hp.1.2.2 hu)]
  exact withDensity_absolutelyContinuous _ _ hp.2

/-- Some loop which does not pass through ∞ has positive area. -/
def Loud (W : Window) : Set (Fld W × LoopCollection) := {x | S08.loopCounting x.2 {L | (x.1, L) ∉ P793.Quiet W} ≠ 0}

theorem measurableSet_loud (W : Window) : MeasurableSet (Loud W) := by
  let κ : Kernel (Fld W × LoopCollection) Loop := P170.countingKernel.comap Prod.snd measurable_snd
  have hQ : MeasurableSet {p : (Fld W × LoopCollection) × Loop | (p.1.1, p.2) ∉ P793.Quiet W} :=
    ((P793.measurableSet_quiet W).preimage (measurable_fst.fst.prodMk measurable_snd)).compl
  have : IsSFiniteKernel κ := by unfold κ; infer_instance
  exact ((Kernel.measurable_kernel_prodMk_left (κ := κ) hQ) (measurableSet_singleton 0)).compl

theorem notMem_loud {W : Window} {x : Fld W × LoopCollection} : x ∉ Loud W ↔ ∀ i : Occurrence x.2, (x.1, occurrenceLoop i) ∈ P793.Quiet W := by
  have hQ : MeasurableSet {L : Loop | (x.1, L) ∉ P793.Quiet W} := (measurable_prodMk_left (P793.measurableSet_quiet W)).compl
  rw [Loud, mem_ofPred_eq, not_not, P793.counting_eq_zero hQ]
  simp only [mem_ofPred_eq, not_not]

theorem pair_null {W : Window} {M : Measure (Fld W)} {ν : Measure LoopCollection} [SFinite M] [SFinite ν]
    (hf : ∀ N : Set ℂ, MeasurableSet N → volume N = 0 → ∀ᵐ h ∂M, S41.area 2 h N = 0)
    (hw : ∀ᵐ Γ ∂ν, ∀ i : Occurrence Γ, pole ∉ (occurrenceLoop i).trace → volume (flat (occurrenceLoop i).trace) = 0) :
    ∀ᵐ x ∂M.prod ν, x ∉ Loud W := by
  have mB : MeasurableSet {x : Fld W × LoopCollection | x ∉ Loud W} := (measurableSet_loud W).compl
  refine (Measure.ae_prod_iff_ae_ae mB).2 ((Measure.ae_ae_comm mB).2 ?_)
  filter_upwards [hw] with Γ hΓ
  have : Countable (Occurrence Γ) := ST3.occurrence_countable Γ
  have hi : ∀ i : Occurrence Γ, ∀ᵐ h ∂M, (h, occurrenceLoop i) ∈ P793.Quiet W := fun i => by
    by_cases hi : pole ∈ (occurrenceLoop i).trace
    · exact ae_of_all _ fun _ => Or.inr hi
    · have hc : IsClosed (flat (occurrenceLoop i).trace) := (P170.trace_isClosed _).preimage OnePoint.continuous_coe
      filter_upwards [hf _ hc.measurableSet (hΓ i hi)] with h hh
      rw [P291.area_two] at hh
      exact Or.inl hh
  filter_upwards [ae_all_iff.2 hi] with h hh
  exact notMem_loud.2 hh

theorem nest_null : ∀ᵐ Γ ∂nest, ∀ i : Occurrence Γ, volume (flat (occurrenceLoop i).trace) = 0 := by
  filter_upwards [P793.disk_null one_pos (nest_spec nested)] with Γ hΓ i
  exact not_not.1 ((P793.counting_eq_zero P793.measurableSet_fat).1 hΓ i)

/-- Turning the loops instead of the field. -/
theorem loud_turn {θ : ℝ} {h : PField} (hT : P760.Turns h) {Γ : LoopCollection} (H : (turnBy 2 θ h, Γ) ∉ Loud pWin) : (h, turnL θ Γ) ∉ Loud pWin := by
  rw [notMem_loud] at H ⊢
  obtain ⟨e, he⟩ := ST3.mapCollection_spec (mulS (turnC θ) (turnC_ne θ)) Γ
  intro j
  obtain ⟨i, rfl⟩ := e.surjective j
  change (h, occurrenceLoop (e i)) ∈ _
  rw [he i]
  rcases H i with hi | hi
  · left
    change S01.criticalChaos h (flat ((occurrenceLoop i).map (mulS (turnC θ) (turnC_ne θ))).trace) = 0
    rw [mul_trace, flat_mul]
    have hc : IsClosed ((fun z => turnC θ * z) '' flat (occurrenceLoop i).trace) :=
      (Homeomorph.mulLeft₀ (turnC θ) (turnC_ne θ)).isClosedMap _ ((P170.trace_isClosed _).preimage OnePoint.continuous_coe)
    have ht := (hT (turnC θ) (turnC_norm θ)).2
    rw [P291.area_two, P291.area_two] at ht
    rw [← ht, Measure.map_apply (measurable_const_mul _) hc.measurableSet, preimage_image_eq _ (mul_right_injective₀ (turnC_ne θ))]
    exact hi
  · right
    change pole ∈ ((occurrenceLoop i).map (mulS (turnC θ) (turnC_ne θ))).trace
    rw [mul_trace]
    exact ⟨pole, hi, rfl⟩

theorem angle_prob : angleLaw univ ≠ 0 := by
  rw [angleLaw, Measure.smul_apply, Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero, smul_eq_mul]
  exact mul_ne_zero (ENNReal.inv_ne_zero.2 ENNReal.ofReal_ne_top) (ENNReal.ofReal_pos.2 (by positivity)).ne'

/-- **The loops of the disk have area 0.** -/
theorem core_null (hE : E1_polar) {l : ℝ} (hl : 0 < l) : ∀ᵐ x ∂coreLaw l, ∀ i : Occurrence x.2, pole ∉ (occurrenceLoop i).trace →
    S41.area 2 x.1 (flat (occurrenceLoop i).trace) = 0 := by
  have := P626.markedDisk_sfinite l
  have : SFinite (discLaw 2 l) := by unfold discLaw; infer_instance
  have : SFinite angleLaw := by unfold angleLaw; infer_instance
  have : SFinite (spunLaw 2 l) := by unfold spunLaw; infer_instance
  have h1 : ∀ᵐ x ∂(spunLaw 2 l).prod nest, x ∉ Loud pWin :=
    pair_null (fun N hN h0 => spun_null hE hl hN h0) (nest_null.mono fun Γ h i _ => h i)
  obtain ⟨e, hm⟩ := map_left (μ := angleLaw.prod (discLaw 2 l)) (ν := nest) turnBy_meas.aemeasurable
  rw [spunLaw, e] at h1
  have h2 := ae_of_ae_map hm h1
  have h3 : ∀ᵐ x ∂(angleLaw.prod (discLaw 2 l)).prod nest, P760.Turns x.1.2 :=
    Measure.quasiMeasurePreserving_fst.ae (Measure.quasiMeasurePreserving_snd.ae (P760.disc_turns hl))
  have h4 : ((angleLaw.prod (discLaw 2 l)).prod nest) (turnMap ⁻¹' Loud pWin) = 0 := by
    have : ∀ᵐ x ∂(angleLaw.prod (discLaw 2 l)).prod nest, turnMap x ∉ Loud pWin := by
      filter_upwards [h2, h3] with x hx ht using loud_turn ht hx
    exact measure_eq_zero_iff_ae_notMem.2 this
  have mL := measurableSet_loud pWin
  have h5 := (Measure.measure_prod_null (turnMap_meas mL)).1 h4
  have h6 : ∀ᵐ p ∂angleLaw.prod (discLaw 2 l), nest (Prod.mk p.2 ⁻¹' Loud pWin) = 0 := by
    filter_upwards [h5] with p hp
    rw [← turnMap_section nested mL p]; exact hp
  have h7 := Measure.ae_ae_of_ae_prod h6
  have : (ae angleLaw).NeBot := ae_neBot.2 fun h => angle_prob (by rw [h]; rfl)
  obtain ⟨θ, hθ⟩ := h7.exists
  have h8 : ∀ᵐ x ∂(discLaw 2 l).prod nest, x ∉ Loud pWin := measure_eq_zero_iff_ae_notMem.1 ((Measure.measure_prod_null mL).2 hθ)
  filter_upwards [h8] with x hx i hi
  rw [P291.area_two]
  exact (notMem_loud.1 hx i).resolve_right hi

end CriticalFK.P941
