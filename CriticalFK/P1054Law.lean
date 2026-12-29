import CriticalFK.P615Transfer
import CriticalFK.P615Contract
import CriticalFK.P941Null
import CriticalFK.P1002Loops
import CriticalFK.P783Loops
import CriticalFK.P607Mark

/-! P1054, part 1: almost sure properties of the marked half-plane in the chart of its mark: the first loop can be cut, and no loop passes through the mark. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1054
open S49 ST3 P615

/-- A property which does not see the constants and holds at the perimeter 1 holds on a full Borel set. -/
theorem full_of {P : Core → Prop} (h : ∀ᵐ y ∂coreLaw 1, P y) (inv : ∀ c y, P y → P (shiftCore c y)) : ∃ E, Full E ∧ ∀ y ∈ E, P y := by
  obtain ⟨E₁, h1, m1, h2⟩ := h.exists_measurable_mem
  have mE : ∀ c : ℝ, MeasurableSet {y | shiftCore c y ∈ E₁} := fun c => measurable_shiftCore c m1
  refine ⟨{y | shiftCore (-Real.log (per y)) y ∈ E₁}, ⟨?_, fun l hl => ?_⟩, fun y hy => ?_⟩
  · exact (measurable_shiftCore_pair.comp ((Real.measurable_log.comp measurable_per).neg.prodMk measurable_id)) m1
  · have e := coreLaw_scale one_pos hl
    rw [mul_one] at e
    have h3 : ∀ᵐ y ∂coreLaw l, shiftCore (-Real.log l) y ∈ E₁ := by
      rw [e]
      refine Measure.ae_smul_measure ((ae_map_iff (measurable_shiftCore _).aemeasurable (mE _)).2 ?_) _
      filter_upwards [h1] with y hy
      rw [shiftCore_back]; exact hy
    filter_upwards [h3, per_ae hl] with y hy hp
    show shiftCore (-Real.log (per y)) y ∈ E₁
    rw [hp]; exact hy
  · have h3 := inv (Real.log (per y)) _ (h2 _ hy)
    have h4 := shiftCore_back (-Real.log (per y)) y
    rw [neg_neg] at h4
    rwa [h4] at h3

theorem nest_moves {R : Reader} (hR : Reads R) (h0 : S41.D2 ≠ 0) {w w' : ℂ} (hw : w ∈ H) (hw' : w' ∈ H) :
    nest.map (mapCollection ((P612.diskChart w hw).symm.trans (P612.diskChart w' hw'))) = nest := by
  have : NeZero S41.D2 := ⟨h0⟩
  obtain ⟨h, hh⟩ := (P1002.loop_fibers hR).exists
  have mK : Measurable (fun ψ => R.disk (h, ψ)) := hR.meas.1.comp measurable_prodMk_left
  conv_lhs => rw [← hh w hw]
  rw [Measure.map_map (f := fun ψ => mapCollection (P612.diskChart w hw) (R.disk (h, ψ))) (mapCollection_continuous _).measurable
    ((mapCollection_continuous _).measurable.comp mK), ← hh w' hw']
  congr 1
  funext ψ
  show mapCollection _ (mapCollection _ _) = _
  rw [← P38.mapCollection_trans]
  congr 1
  exact Homeomorph.ext fun z => congrArg (P612.diskChart w' hw') ((P612.diskChart w hw).symm_apply_apply z)

/-- **No loop passes through the mark.** -/
theorem nest_zero {R : Reader} (hR : Reads R) (h0 : S41.D2 ≠ 0) : ∀ᵐ Γ ∂nest, ∀ i : Occurrence Γ, pt 0 ∉ (occurrenceLoop i).trace := by
  let F : (ℂ × LoopCollection) × Loop → ℝ≥0∞ := fun q => if pt q.1.1 ∈ q.2.trace then 1 else 0
  have hF : Measurable F := Measurable.ite
    ((measurable_snd.prodMk (OnePoint.continuous_coe.measurable.comp measurable_fst.fst)) P170.measurableSet_trace) measurable_const measurable_const
  have h := P783.count_swap (volume.restrict (Metric.ball (0 : ℂ) 1)) nest hF
  have hz : ∫⁻ Γ, ∫⁻ L, ∫⁻ z, F ((z, Γ), L) ∂volume.restrict (Metric.ball (0 : ℂ) 1) ∂S08.loopCounting Γ ∂nest = 0 := by
    refine (lintegral_congr_ae ?_).trans lintegral_zero
    filter_upwards [P941.nest_null] with Γ hΓ
    refine (lintegral_congr_ae ?_).trans lintegral_zero
    filter_upwards [P783.ae_counting (Q := fun L => volume (flat L.trace) = 0) hΓ] with L hL
    refine (lintegral_congr_ae ?_).trans lintegral_zero
    filter_upwards [ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.1 hL)] with z hz
    exact ite_eq_right hz
  rw [hz] at h
  have hK : Measurable fun x : ℂ × LoopCollection => ∫⁻ L, F (x, L) ∂S08.loopCounting x.2 :=
    hF.lintegral_kernel_prod_right' (κ := P170.countingKernel.comap Prod.snd measurable_snd)
  have h1 := (lintegral_eq_zero_iff hK.lintegral_prod_right').1 h.symm
  have : (ae (volume.restrict (Metric.ball (0 : ℂ) 1))).NeBot := ae_neBot.2 fun h => by
    have := Measure.restrict_eq_zero.1 h
    exact (Metric.measure_ball_pos volume (0 : ℂ) one_pos).ne' this
  obtain ⟨z, hz1, hz2⟩ := (h1.and (ae_restrict_mem Metric.isOpen_ball.measurableSet)).exists
  have h2 := (lintegral_eq_zero_iff (hK.comp measurable_prodMk_left)).1 hz1
  have h3 : ∀ᵐ Γ ∂nest, ∀ i : Occurrence Γ, pt z ∉ (occurrenceLoop i).trace := by
    filter_upwards [h2] with Γ hΓ i hi
    have h4 := (lintegral_eq_zero_iff (hF.comp measurable_prodMk_left)).1 (hΓ : ∫⁻ L, F ((z, Γ), L) ∂S08.loopCounting Γ = 0)
    have := ST3.occurrence_countable Γ
    have h5 := Measure.ae_sum_iff.1 h4 i
    rw [ae_dirac_eq] at h5
    have h6 : F ((z, Γ), occurrenceLoop i) = 0 := h5
    simp only [F, ite_eq_left hi] at h6
    exact one_ne_zero h6
  have hz' : ‖z‖ < 1 := by simpa using hz2
  have hI : Complex.I ∈ H := show 0 < Complex.I.im by simp
  rw [← nest_moves hR h0 (P612.rootH_mem hI hz') hI] at h3
  filter_upwards [ae_of_ae_map (mapCollection_continuous _).measurable.aemeasurable h3] with Γ hΓ i hi
  obtain ⟨e, he⟩ := mapCollection_spec ((P612.diskChart _ (P612.rootH_mem hI hz')).symm.trans (P612.diskChart _ hI)) Γ
  apply hΓ (e i)
  rw [he, P38.loop_map_trace]
  refine ⟨pt 0, hi, ?_⟩
  show P612.diskChart _ hI (P612.rootChart _ (P612.rootH_mem hI hz') (pt 0)) = pt z
  rw [P612.rootChart_zero, P612.diskChart_rootH hI hz']

/-- What is used of the view. -/
def Nice (y : Core) : Prop :=
  (∀ L z, (∃ i : Occurrence y.2, occurrenceLoop i = L) → (y.2, L) ∈ aroundAt 0 → z ∈ flat L.trace → ∃ O I, Hole 0 y L z O I) ∧
    ∀ i : Occurrence y.2, pt 0 ∉ (occurrenceLoop i).trace

theorem nice_shift (c : ℝ) (y : Core) (h : Nice y) : Nice (shiftCore c y) :=
  ⟨fun L z hi ha hz => by
    obtain ⟨O, I, h1⟩ := h.1 L z hi ha hz
    exact ⟨_, _, hole_shift h1 c⟩, h.2⟩

theorem nice_ae (hh : HoleAll) {R : Reader} (hR : Reads R) (hL : RoundLaw R) : ∀ᵐ p ∂markedLaw, Nice (view R p) := by
  by_cases h0 : S41.D2 = 0
  · have : markedLaw = 0 := by simp [markedLaw, S44.duoLaw, h0]
    rw [this]; simp
  have := (P601.E1_marks_of 1 one_pos).1
  have h1 : ∀ᵐ y ∂coreLaw 1, Nice y := by
    filter_upwards [hh 1 one_pos, (Measure.quasiMeasurePreserving_snd (μ := discLaw 2 1)).ae (nest_zero hR h0)] with y hy hz
    refine ⟨?_, hz⟩
    rintro _ z ⟨i, rfl⟩ ha hp
    obtain ⟨O, I, h⟩ := hy i ha.1 z hp
    exact ⟨O, I, ⟨i, rfl⟩, ha, h⟩
  obtain ⟨E, hE, hP⟩ := full_of h1 nice_shift
  filter_upwards [hL.view_ae hE] with p hp using hP _ hp

end CriticalFK.P1054
#print axioms CriticalFK.P1054.nice_ae
