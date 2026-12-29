import CriticalFK.P795Base
import CriticalFK.S49Statements1
import CriticalFK.S49Statements3

/-! P795: a cut of the sphere is not the zero measure, because the whole-plane loops have loops around 0. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P795
open S49 ST3

/-- The chain of the loops around 0 is not empty. -/
theorem counting_ne_zero (h : S49.E4_chain) : ¬ ∀ᵐ Γ ∂S49.whole, S49.counting S49.around Γ = 0 := by
  intro H
  have hz : S08.chainCampbell S49.whole = 0 := by
    unfold S08.chainCampbell
    have hae : (fun Γ => Measure.sum (fun i : Occurrence Γ =>
        let η := occurrenceLoop i
        if S08.surroundsZero η then Measure.dirac
          (S08.logRadius η, S08.normalizedMap η, S08.loopSpan η, S08.nextDrop Γ η) else 0))
        =ᵐ[S49.whole] fun _ => (0 : Measure (ℝ × S08.ChainShape)) := by
      filter_upwards [H] with Γ hΓ
      refine Measure.sum_eq_zero.2 fun i => ?_
      have hi : ¬ S08.surroundsZero (occurrenceLoop i) := by
        intro hi
        have h1 : S49.counting S49.around Γ univ = 0 := by rw [hΓ]; rfl
        rw [S49.counting, Measure.restrict_apply_univ] at h1
        have h2 := Measure.le_sum_apply (fun i : Occurrence Γ => Measure.dirac (occurrenceLoop i))
          {L | (Γ, L) ∈ S49.around} |>.trans' (ENNReal.le_tsum i)
        have h3 : (1 : ℝ≥0∞) ≤ Measure.dirac (occurrenceLoop i) {L | (Γ, L) ∈ S49.around} := by
          refine le_trans (le_of_eq ?_) Measure.le_dirac_apply
          rw [indicator_of_mem (by exact hi)]; rfl
        exact one_ne_zero (le_antisymm ((h3.trans h2).trans_eq h1) zero_le)
      exact ite_eq_right hi
    rw [Measure.bind_congr_right hae]
    simp
  have hp := h.1.measure_univ
  rw [S08.chainShapeLaw, hz] at hp
  simp at hp

theorem twoEnded_ne_zero (hE : S49.E1_twoEnded) : twoEnded ≠ 0 := by
  intro h
  have hm := hE.2.2.2.2.1
  rw [h, Measure.map_zero] at hm
  have h1 := congrArg (fun μ : Measure ℝ => μ (Icc 1 2)) hm
  simp only [Measure.coe_zero, Pi.zero_apply] at h1
  rw [withDensity_apply _ measurableSet_Icc, eq_comm,
    lintegral_eq_zero_iff (by fun_prop), Measure.restrict_restrict measurableSet_Icc,
    inter_eq_left.2 (show Icc (1 : ℝ) 2 ⊆ Ioi 0 from fun x hx => one_pos.trans_le hx.1),
    Filter.EventuallyEq, ae_restrict_iff' measurableSet_Icc] at h1
  have h2 : volume (Icc (1 : ℝ) 2) = 0 := by
    refine measure_mono_null (fun x hx => ?_) (ae_iff.1 h1)
    intro hc
    have := hc hx
    have hx0 : (0 : ℝ) < x := one_pos.trans_le hx.1
    exact (ENNReal.ofReal_pos.2 (inv_pos.2 hx0)).ne' this
  rw [Real.volume_Icc] at h2
  norm_num at h2

/-- **A cut of the sphere is not zero.** -/
theorem cut_ne_zero (h : S49.E4_chain) (hE : S49.E1_twoEnded)
    {J : Measure (Rec deletedPlane)} (H : SphereCut J) : J ≠ 0 := by
  rintro rfl
  have hb := H.base
  rw [Measure.map_zero, eq_comm] at hb
  have hu := congrArg (fun μ : Measure ((Fld deletedPlane × LoopCollection) × Loop) => μ univ) hb
  have hf : Measurable fun Γ : LoopCollection => S49.counting S49.around Γ univ :=
    (Measure.measurable_coe MeasurableSet.univ).comp H.count
  simp only [Measure.coe_zero, Pi.zero_apply] at hu
  rw [Measure.bind_apply MeasurableSet.univ (measurable_base H.count).aemeasurable] at hu
  have hk : ∀ x : Fld deletedPlane × LoopCollection,
      (S49.counting S49.around x.2).map (Prod.mk x) univ = S49.counting S49.around x.2 univ := by
    intro x
    rw [Measure.map_apply measurable_prodMk_left MeasurableSet.univ, preimage_univ]
  simp only [hk] at hu
  rw [← lintegral_map (μ := twoEnded.prod S49.whole) hf measurable_snd, Measure.map_snd_prod,
    lintegral_smul_measure, smul_eq_mul, mul_eq_zero] at hu
  rcases hu with hu | hu
  · exact twoEnded_ne_zero hE (Measure.measure_univ_eq_zero.1 hu)
  · rw [lintegral_eq_zero_iff hf] at hu
    exact counting_ne_zero h (hu.mono fun Γ hΓ => Measure.measure_univ_eq_zero.1 hΓ)

/-- An almost sure property of the field of the sphere holds for the field of a cut. -/
theorem cut_field_ae {J : Measure (Rec deletedPlane)} (H : SphereCut J) {S : Set CField}
    (hS : MeasurableSet S) (h : ∀ᵐ k ∂twoEnded, k ∈ S) : ∀ᵐ r ∂J, r.1.1.1 ∈ S := by
  have mf : Measurable fun y : (Fld deletedPlane × LoopCollection) × Loop => y.1.1 :=
    measurable_fst.comp measurable_fst
  have hb : ∀ᵐ y ∂J.map Prod.fst, y.1.1 ∈ S := by
    rw [ae_iff, H.base]
    change ((twoEnded.prod S49.whole).bind _) ((fun y : (Fld deletedPlane × LoopCollection) × Loop => y.1.1) ⁻¹' Sᶜ) = 0
    rw [Measure.bind_apply (mf hS.compl) (measurable_base H.count).aemeasurable]
    have h2 : ∀ᵐ x ∂twoEnded.prod S49.whole, x.1 ∈ S := Measure.quasiMeasurePreserving_fst.ae h
    refine (lintegral_congr_ae (h2.mono fun x hx => ?_)).trans lintegral_zero
    show ((S49.counting S49.around x.2).map (Prod.mk x)) ((fun y : (Fld deletedPlane × LoopCollection) × Loop => y.1.1) ⁻¹' Sᶜ) = 0
    rw [Measure.map_apply measurable_prodMk_left (mf hS.compl)]
    have he : Prod.mk x ⁻¹' ((fun y : (Fld deletedPlane × LoopCollection) × Loop => y.1.1) ⁻¹' Sᶜ) = ∅ := by
      ext L; simp [hx]
    rw [he, measure_empty]
  exact ae_of_ae_map measurable_fst.aemeasurable hb

#print axioms cut_ne_zero
#print axioms cut_field_ae
end CriticalFK.P795
