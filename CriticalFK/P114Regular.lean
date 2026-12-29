import CriticalFK.S05DefsSurfaces
import CriticalFK.P91Split
import IGBlueprint.Lib.N21_1Pair
import MoT.Pf.S24_L3Aux
import IGBlueprint.Lib.N36_3Change

/-! P114: "the boundary measure is a length measure of the circle" is a property of the disk,
not of its chart: it is measurable and invariant under the automorphisms. -/
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint MoT
open scoped ENNReal NNReal ComplexConjugate
namespace CriticalFK.P114
open CriticalFK.S04

/-- `CircleLength` without the value of the total mass. -/
def Reg (ν : Measure ℂ) : Prop :=
  ν boundaryCircleᶜ = 0 ∧ ν univ ≠ 0 ∧ (∀ z, ν {z} = 0) ∧
    ∀ O : Set ℂ, IsOpen O → (O ∩ boundaryCircle).Nonempty → 0 < ν O

theorem Reg.length {ν : Measure ℂ} [IsFiniteMeasure ν] (h : Reg ν) :
    0 < (ν univ).toReal ∧ CircleLength ν (ν univ).toReal :=
  ⟨ENNReal.toReal_pos h.2.1 (measure_ne_top _ _), h.1,
    (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm, h.2.2⟩

theorem reg_of_length {ν : Measure ℂ} {s : ℝ} (hs : 0 < s) (h : CircleLength ν s) : Reg ν :=
  ⟨h.1, by rw [h.2.1]; exact (ENNReal.ofReal_pos.2 hs).ne', h.2.2⟩

theorem measurableSet_reg : MeasurableSet {ν : FiniteMeasure ℂ | Reg ν} := by
  have hb := TopologicalSpace.isBasis_countableBasis ℂ
  have hm : ∀ B : Set ℂ, MeasurableSet B → Measurable fun ν : FiniteMeasure ℂ => (ν : Measure ℂ) B :=
    fun B hB => (Measure.measurable_coe hB).comp measurable_subtype_coe
  have e : {ν : FiniteMeasure ℂ | Reg ν} = {ν : FiniteMeasure ℂ | (ν : Measure ℂ) boundaryCircleᶜ = 0} ∩
      ({ν : FiniteMeasure ℂ | (ν : Measure ℂ) univ = 0}ᶜ ∩
        ({ν : FiniteMeasure ℂ | ∫⁻ z, (ν : Measure ℂ) {z} ∂P91.lenKer ν = 0} ∩
        ⋂ b ∈ {b ∈ TopologicalSpace.countableBasis ℂ | (b ∩ boundaryCircle).Nonempty},
          {ν : FiniteMeasure ℂ | 0 < (ν : Measure ℂ) b})) := by
    ext ν
    simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter, Reg, P91.noAtom_iff, mem_compl_iff]
    refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
      ⟨fun h b hbb => h b (hb.isOpen hbb.1) hbb.2, fun h O hO ⟨z, hz, hzc⟩ => ?_⟩
    obtain ⟨b, hbb, hzb, hbO⟩ := hb.exists_subset_of_mem_open hz hO
    exact (h b ⟨hbb, z, hzb, hzc⟩).trans_le (measure_mono hbO)
  rw [e]
  refine (measurableSet_eq_fun (hm _ P91.measurableSet_circle.compl) measurable_const).inter
    ((measurableSet_eq_fun (hm _ MeasurableSet.univ) measurable_const).compl.inter
      ((measurableSet_eq_fun (Measurable.lintegral_kernel_prod_right' P91.measurable_atom)
        measurable_const).inter
        (MeasurableSet.biInter ((TopologicalSpace.countable_countableBasis ℂ).mono fun b hb => hb.1)
          fun b hb' => measurableSet_lt measurable_const (hm _ (hb.isOpen hb'.1).measurableSet))))

/-! ## Invariance -/

theorem ball_or {z : ℂ} (hz : z ∈ Metric.closedBall (0 : ℂ) 1) :
    z ∈ Metric.ball (0 : ℂ) 1 ∨ z ∈ boundaryCircle := by
  rw [mem_closedBall_zero_iff] at hz
  rcases hz.lt_or_eq with h | h
  · exact Or.inl (mem_ball_zero_iff.2 h)
  · exact Or.inr h

theorem circle_closed : boundaryCircle ⊆ Metric.closedBall (0 : ℂ) 1 := fun z hz => by
  rw [mem_closedBall_zero_iff]; exact le_of_eq hz

/-- An automorphism of the disk which extends continuously is a homeomorphism of the circle. -/
theorem auto_circle {f : ℂ → ℂ} (hf : ConfOnto f dWin dWin)
    (hc : ContinuousOn f (Metric.closedBall 0 1)) :
    InjOn f (Metric.closedBall 0 1) ∧ BijOn f boundaryCircle boundaryCircle := by
  have hP : points dWin = IGBlueprint.D := Lib.N21_1Pair.points_diskWin
  have hd : DifferentiableOn ℂ f IGBlueprint.D := hP ▸ hf.1
  have hb : BijOn f IGBlueprint.D IGBlueprint.D := hP ▸ hf.2
  obtain ⟨a, ha, h0⟩ := hb.surjOn (show (0 : ℂ) ∈ IGBlueprint.D from Metric.mem_ball_self one_pos)
  obtain ⟨l, hl, he⟩ := Lib.N36_3.disk_automorphism hd hb ha h0
  have ha1 : ‖a‖ < 1 := mem_ball_zero_iff.1 ha
  have hcl : closure IGBlueprint.D = Metric.closedBall (0 : ℂ) 1 := closure_ball _ one_ne_zero
  have heq : EqOn f (MoT.Pf.S24_L3.mob a l) (Metric.closedBall 0 1) := by
    refine EqOn.of_subset_closure (s := IGBlueprint.D) (fun y hy => he y hy) hc
      (MoT.Pf.S24_L3.continuousOn_mob ha1) Metric.ball_subset_closedBall hcl.symm.subset
  have hi : InjOn f (Metric.closedBall 0 1) := by
    intro z hz w hw h
    rw [heq hz, heq hw] at h
    have h1 := MoT.Pf.S24_L3.dist_mob_ge ha1 hl (mem_closedBall_zero_iff.1 hz)
      (mem_closedBall_zero_iff.1 hw)
    rw [h, dist_self] at h1
    have h2 : 0 < (1 - ‖a‖ ^ 2) / 4 := by nlinarith [norm_nonneg a]
    exact dist_le_zero.1 (nonpos_of_mul_nonpos_right h1 h2)
  have hm : MapsTo f (Metric.closedBall 0 1) (Metric.closedBall 0 1) := by
    have := hb.mapsTo.closure_of_continuousOn (hcl.symm ▸ hc)
    rwa [hcl] at this
  refine ⟨hi, fun z hz => ?_, hi.mono circle_closed, fun w hw => ?_⟩
  · rcases ball_or (hm (circle_closed hz)) with h | h
    · obtain ⟨y, hy, e⟩ := hb.surjOn h
      have := hi (Metric.ball_subset_closedBall hy) (circle_closed hz) e
      subst this
      exact absurd (show ‖y‖ = 1 from hz) (mem_ball_zero_iff.1 hy).ne
    · exact h
  · obtain ⟨x, hx, e⟩ := MoT.Pf.S24_L3.mob_surj ha1 hl (le_of_eq hw : ‖w‖ ≤ 1)
    have hx' : x ∈ Metric.closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 hx
    rcases ball_or hx' with h | h
    · have h1 := hb.mapsTo h
      rw [heq hx', e] at h1
      exact absurd (show ‖w‖ = 1 from hw) (mem_ball_zero_iff.1 h1).ne
    · exact ⟨x, h, (heq hx').trans e⟩

theorem reg_map {f : ℂ → ℂ} (hf : ConfOnto f dWin dWin)
    (hc : ContinuousOn f (Metric.closedBall 0 1)) {ν : Measure ℂ} (h0 : ν boundaryCircleᶜ = 0) :
    Reg (ν.map f) ↔ Reg ν := by
  obtain ⟨-, hb⟩ := auto_circle hf hc
  have hae : ∀ᵐ z ∂ν, z ∈ boundaryCircle := h0
  have hm : AEMeasurable f ν := by
    rw [← Measure.restrict_eq_self_of_ae_mem (hae.mono fun z hz => circle_closed hz)]
    exact hc.aemeasurable Metric.isClosed_closedBall.measurableSet
  have hle : ∀ {A B : Set ℂ}, A ∩ boundaryCircle ⊆ B → ν A ≤ ν B := fun {A B} h =>
    measure_mono_ae (hae.mono fun z hz hA => h ⟨hA, hz⟩)
  have hs : ∀ B : Set ℂ, MeasurableSet B → ν.map f B = ν (f ⁻¹' B) := fun B hB =>
    Measure.map_apply_of_aemeasurable hm hB
  have hcirc : IsCompact boundaryCircle := by
    refine (isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset ?_ circle_closed
    exact isClosed_eq continuous_norm continuous_const
  constructor
  · rintro ⟨-, h2, h3, h4⟩
    refine ⟨h0, ?_, fun z => ?_, fun O hO ⟨x, hx, hxc⟩ => ?_⟩
    · rwa [hs _ MeasurableSet.univ, preimage_univ] at h2
    · have := h3 (f z)
      rw [hs _ (measurableSet_singleton _)] at this
      exact measure_mono_null (by simp) this
    · have hK : IsCompact (f '' (boundaryCircle \ O)) :=
        (hcirc.diff hO).image_of_continuousOn (hc.mono (sdiff_subset.trans circle_closed))
      have h5 := h4 (f '' (boundaryCircle \ O))ᶜ hK.isClosed.isOpen_compl
        ⟨f x, fun ⟨y, hy, e⟩ => hy.2 (hb.injOn hy.1 hxc e ▸ hx), hb.mapsTo hxc⟩
      rw [hs _ hK.isClosed.measurableSet.compl] at h5
      refine h5.trans_le (hle fun y hy => ?_)
      by_contra hyO
      exact hy.1 ⟨y, ⟨hy.2, hyO⟩, rfl⟩
  · rintro ⟨-, h2, h3, h4⟩
    refine ⟨?_, ?_, fun z => ?_, fun O hO ⟨z, hz, hzc⟩ => ?_⟩
    · rw [hs _ P91.measurableSet_circle.compl]
      refine measure_mono_null_ae (hae.mono fun y hy h => ?_) (measure_empty (μ := ν))
      exact h (hb.mapsTo hy)
    · rwa [hs _ MeasurableSet.univ, preimage_univ]
    · rw [hs _ (measurableSet_singleton _)]
      by_cases hz : ∃ x ∈ boundaryCircle, f x = z
      · obtain ⟨x, hx, e⟩ := hz
        refine le_antisymm ((hle (B := {x}) fun y hy => ?_).trans (h3 x).le) zero_le
        exact hb.injOn hy.2 hx ((show f y = z from hy.1).trans e.symm)
      · refine le_antisymm ((hle (B := ∅) fun y hy => ?_).trans measure_empty.le) zero_le
        exact hz ⟨y, hy.2, hy.1⟩
    · obtain ⟨x, hx, e⟩ := hb.surjOn hzc
      obtain ⟨U, hU, hUe⟩ := continuousOn_iff'.1 hc O hO
      have hxU : x ∈ U := by
        have : x ∈ f ⁻¹' O ∩ Metric.closedBall 0 1 := ⟨by rw [mem_preimage, e]; exact hz, circle_closed hx⟩
        rw [hUe] at this; exact this.1
      rw [hs _ hO.measurableSet]
      refine (h4 U hU ⟨x, hxU, hx⟩).trans_le (hle fun y hy => ?_)
      have : y ∈ U ∩ Metric.closedBall 0 1 := ⟨hy.1, circle_closed hy.2⟩
      rw [← hUe] at this; exact this.1

open Classical in
/-- The test: 1 if the boundary measure is a length measure. -/
def good (ν : FiniteMeasure ℂ) : ℝ≥0∞ := if Reg ν then 1 else 0

theorem good_le (ν : FiniteMeasure ℂ) : good ν ≤ 1 := by unfold good; split_ifs <;> simp

theorem good_eq {ν : FiniteMeasure ℂ} (h : Reg ν) : good ν = 1 := by unfold good; simp [h]

theorem reg_of_good {ν : FiniteMeasure ℂ} (h : good ν ≠ 0) : Reg ν := by
  by_contra h0; exact h (by unfold good; simp [h0])

theorem good_congr {ν μ : FiniteMeasure ℂ} (h : Reg ν ↔ Reg μ) : good ν = good μ := by
  by_cases h0 : Reg ν
  · rw [good_eq h0, good_eq (h.1 h0)]
  · unfold good; rw [if_neg h0, if_neg fun h1 => h0 (h.2 h1)]

theorem measurable_good : Measurable good :=
  Measurable.ite measurableSet_reg measurable_const measurable_const

theorem good_root (γ : ℝ) : S05.RootInvariant γ (fun d : S05.D => good d.1.2.2) := by
  intro d d' f _ h' hf hc _ _ hb
  have : Reg (d.1.2.2 : Measure ℂ) ↔ Reg (d'.1.2.2 : Measure ℂ) := by
    rw [hb]; exact reg_map hf hc h'.2
  exact good_congr this

theorem good_mark (γ : ℝ) : S05.MarkInvariant γ (fun d : S05.MarkedD => good d.1.1.2.2) := by
  intro d d' f _ h' hf hc _ _ hb
  have : Reg (d.1.1.2.2 : Measure ℂ) ↔ Reg (d'.1.1.2.2 : Measure ℂ) := by
    rw [hb]; exact reg_map hf hc h'.2
  exact good_congr this

end CriticalFK.P114
