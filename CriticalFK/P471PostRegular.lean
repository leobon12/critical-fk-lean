import CriticalFK.P471CriticalParent
import CriticalFK.P471AlmostLaw
import CriticalFK.P231BranchGood
import CriticalFK.P114Marks
import CriticalFK.P143Transfer

/-! Boundary regularity from the marked law, including at stopping jumps. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P471
open S04 S05 S07

theorem critical_K_good {s : ℝ} (hs : 0 < s) :
    ∫⁻ d, P114.good d.1.2.2 ∂K 2 s = 1 := by
  have := K_probability hs
  rw [lintegral_congr_ae ((K_parent_boundary hs).mono fun d hd =>
    P114.good_eq (P114.reg_of_length hs hd.2.2.1)), lintegral_one, measure_univ]

theorem critical_J_good {z : ℝ × ℝ} (hz : z ∈ F04.positiveQuadrant) :
    ∫⁻ d, P114.good d.1.1.2.2 ∂J 2 z = 1 := by
  have h := critical_K_good (add_pos hz.1 hz.2)
  have he : K 2 (z.1 + z.2) = (J 2 z).map Prod.fst := (P91.prescribed_fst _).symm
  rw [he] at h
  exact (lintegral_map
    (P114.measurable_good.comp measurable_fst.snd.snd) measurable_fst).symm.trans h

theorem stoppedLengths_cadlag (z : LengthPath) (t : ℝ≥0) :
    IsCadlag (stoppedPath z t) := by
  exact P143.cadlag_stop t z.property

theorem measurable_stop_value (T : E → ℝ≥0) :
    Measurable[lengthStopPast T] fun e => e.lengths.val (T e) := by
  have hparts : Measurable[lengthStopPast T] fun e => (T e, stoppedPath e.lengths (T e)) :=
    comap_measurable _
  let Z : E → LengthPath := fun e => ⟨stoppedPath e.lengths (T e),
    stoppedLengths_cadlag e.lengths (T e)⟩
  have hz : Measurable[lengthStopPast T] Z := hparts.snd.subtype_mk
  have h := @P104.measurable_eval E (lengthStopPast T) Z T hz hparts.fst
  simpa only [Z, stoppedPath, min_self] using h

theorem lengthStop_measurable {T : E → ℝ≥0} (hT : IsLengthStop T) : Measurable T := by
  apply measurable_of_Iic
  intro t
  exact P104.lengthPast_le (t + 1) _
    (MeasurableSpace.measurableSet_iInf.1 (hT t) ⟨t + 1, lt_add_one t⟩)

/-- The good test has integral equal to the full mass. This argument does not
require measurability of the remaining disk evaluated at a random time. -/
theorem ae_post_regular_of_factorization {Ω : Type} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {X : Ω → CriticalBranch}
    (hm : AEMeasurable X μ) {T : E → ℝ≥0} (hT : Measurable T)
    (hF : MarkedFactorizationOn 2 μ (fun w => (X w).exploration) T (lengthStopPast T))
    (hreg : ∀ᵐ w ∂μ, CornerRegular (branchPath (X w))) :
    ∀ᵐ w ∂μ, Survives (X w).exploration (T (X w).exploration) →
      ∃ b, (X w).exploration.remaining (T (X w).exploration) = some b ∧
        P114.Reg b.disk.1.2.2 := by
  let A : Set E := {e | e.lengths.val (T e) ∈ F04.positiveQuadrant}
  have hQ : MeasurableSet F04.positiveQuadrant :=
    (measurableSet_lt measurable_const measurable_fst).inter
      (measurableSet_lt measurable_const measurable_snd)
  have hA : MeasurableSet[lengthStopPast T] A := measurable_stop_value T hQ
  have hAm : MeasurableSet A :=
    P104.measurable_eval P114.measurable_lengths hT hQ
  have hX : AEMeasurable (fun w => (X w).exploration) μ :=
    P231.measurable_explore.comp_aemeasurable hm
  have hpre : NullMeasurableSet ((fun w => (X w).exploration) ⁻¹' A) μ :=
    hX.nullMeasurable hAm
  have h := hF 0 (fun _ i => i.elim0) measurable_const (fun _ i => i.elim0)
    (fun d => P114.good d.1.1.2.2)
    (P114.measurable_good.comp measurable_fst.fst.snd.snd) (P114.good_mark 2)
    (fun _ => P114.good_le _) (fun i => i.elim0) (fun i => i.elim0)
    (fun i => i.elim0) (fun i => i.elim0) A hA (by
      filter_upwards [hreg] with w hw hwa
      exact ⟨(P231.regular_iff hw _).1 hwa, fun i => i.elim0⟩)
  simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one] at h
  have hr : (∫⁻ w in (fun w => (X w).exploration) ⁻¹' A,
      ∫⁻ d, P114.good d.1.1.2.2 ∂J 2 ((X w).exploration.lengths.val
        (T (X w).exploration)) ∂μ) =
      ∫⁻ _w in (fun w => (X w).exploration) ⁻¹' A, 1 ∂μ := by
    apply lintegral_congr_ae
    exact (ae_restrict_iff'₀ hpre).2 (ae_of_all _ fun w hw => critical_J_good hw)
  have hle : (fun w => postValue (X w).exploration (T (X w).exploration)
      (fun d => P114.good d.1.1.2.2)) ≤ᵐ[μ.restrict ((fun w => (X w).exploration) ⁻¹' A)]
      fun _ => 1 := ae_of_all _ fun w => by
    dsimp only
    unfold postValue
    split
    · exact zero_le
    · exact P114.good_le _
  have hone := ae_eq_of_ae_le_of_lintegral_le hle (by
    rw [h, hr, lintegral_one]; exact measure_ne_top _ _) aemeasurable_const (by rw [h, hr])
  filter_upwards [hreg, (ae_restrict_iff'₀ hpre).1 hone] with w hw hone hs
  have he := hone ((P231.regular_iff hw _).2 hs)
  have hn : postValue (X w).exploration (T (X w).exploration)
      (fun d => P114.good d.1.1.2.2) ≠ 0 := by rw [he]; exact one_ne_zero
  unfold postValue at hn
  split at hn
  · exact (hn rfl).elim
  · rename_i b hb
    exact ⟨b, hb, P114.reg_of_good hn⟩

theorem lengthStopPast_const (t : ℝ≥0) :
    lengthStopPast (D := S05.D) (fun _ => t) = lengthPast t := by
  apply le_antisymm
  · have h : Measurable[lengthPast t] fun e : E => (t, stoppedPath e.lengths t) := by
      let _ := lengthPast (D := S05.D) t
      exact measurable_const.prodMk (comap_measurable _)
    exact h.comap_le
  · have h : Measurable[lengthStopPast (fun _ : E => t)]
        fun e : E => stoppedPath e.lengths t := (comap_measurable
          (fun e : E => (t, stoppedPath e.lengths t))).snd
    exact h.comap_le

theorem ae_post_regular {Ω : Type} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {X : Ω → CriticalBranch}
    (hm : AEMeasurable X μ) (hP : MarkedPastLaw μ X)
    (hreg : ∀ᵐ w ∂μ, CornerRegular (branchPath (X w))) (t : ℝ≥0) :
    ∀ᵐ w ∂μ, Survives (X w).exploration t →
      ∃ b, (X w).exploration.remaining t = some b ∧ P114.Reg b.disk.1.2.2 := by
  apply ae_post_regular_of_factorization hm measurable_const _ hreg
  rw [lengthStopPast_const]
  exact hP.1 t

theorem ae_stopping_post_regular {Ω : Type} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {X : Ω → CriticalBranch}
    (hm : AEMeasurable X μ) (hP : MarkedPastLaw μ X)
    (hreg : ∀ᵐ w ∂μ, CornerRegular (branchPath (X w)))
    {T : E → ℝ≥0} (hT : IsLengthStop T)
    (hsel : ∀ᵐ w ∂μ, Survives (X w).exploration (T (X w).exploration) →
      SelectedJump (X w).exploration (T (X w).exploration)) :
    ∀ᵐ w ∂μ, Survives (X w).exploration (T (X w).exploration) →
      ∃ b, (X w).exploration.remaining (T (X w).exploration) = some b ∧
        P114.Reg b.disk.1.2.2 :=
  ae_post_regular_of_factorization hm (lengthStop_measurable hT) (hP.2 T hT hsel) hreg

#print axioms ae_post_regular_of_factorization
#print axioms ae_post_regular
#print axioms ae_stopping_post_regular
end CriticalFK.P471
