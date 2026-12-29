import CriticalFK.P91Field
import CriticalFK.P47Vague

/-! P91: **`U4_1_marking`**, without any hypothesis. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc MoT.Anc6
open scoped ENNReal Classical

namespace CriticalFK.P91
open CriticalFK.S04

variable {γ s : ℝ}

theorem measurable_finiteVersion : Measurable (finiteVersion : Measure ℂ → FiniteMeasure ℂ) := by
  have hS : MeasurableSet {μ : Measure ℂ | IsFiniteMeasure μ} := by
    have e : {μ : Measure ℂ | IsFiniteMeasure μ} = {μ | μ univ < ⊤} := by
      ext μ; exact ⟨fun h => h.measure_univ_lt_top, fun h => ⟨h⟩⟩
    rw [e]; exact measurableSet_lt (Measure.measurable_coe MeasurableSet.univ) measurable_const
  suffices H : Measurable fun μ : Measure ℂ => (finiteVersion μ : Measure ℂ) from
    H.subtype_mk (h := fun μ => (finiteVersion μ).2)
  have e : (fun μ : Measure ℂ => (finiteVersion μ : Measure ℂ)) = fun μ => if IsFiniteMeasure μ then μ else 0 := by
    funext μ
    by_cases h : IsFiniteMeasure μ
    · rw [finiteVersion_coe, ite_eq_left h]
    · have : finiteVersion μ = 0 := by unfold finiteVersion; exact dite_eq_right h
      rw [this, ite_eq_right h]; rfl
  rw [e]
  exact Measurable.ite hS measurable_id measurable_const

theorem measurable_compactify : Measurable compactify := by
  unfold compactify S04.cayley
  exact (Complex.measurable_exp.sub_const _).div (Complex.measurable_exp.add_const _)

theorem measurable_diskState (hγ : γ ≠ 2) : Measurable (diskState γ) := by
  refine measurable_id.prodMk (Measurable.prodMk ?_ ?_)
  · refine measurable_finiteVersion.comp ((Measure.measurable_map _ measurable_compactify).comp ?_)
    have e : S04.stripArea γ = stripAreaBelow γ := by funext h; exact ite_eq_right hγ
    rw [e]; exact P47.measurable_normalizedChaos γ _
  · have e : (fun h : StripField => finiteVersion ((stripLength γ h).map compactify)) =
        fun h => finiteVersion ((halfLength γ (ofStrip γ h)).map bd) := funext fun h => lengthState_eq γ h
    rw [e]
    exact measurable_finiteVersion.comp ((Measure.measurable_map _ measurable_bd).comp
      ((measurable_halfLength hγ).comp (measurable_ofStrip γ)))

theorem measurable_sample (hγ : Subcritical γ) (s : ℝ) : Measurable fun ω => diskState γ (S04.diskField γ s ω) :=
  (measurable_diskState hγ.2.ne).comp (by rw [diskField_eq hγ.2.ne]; exact P90.measurable_field _ _)

theorem diskLaw_prob (hγ : Subcritical γ) (s : ℝ) : IsProbabilityMeasure (diskLaw γ s) := by
  have h1 : IsProbabilityMeasure (shapeLaw γ) := by
    rw [shapeLaw_eq hγ.2.ne]; exact P90.tilt_probability (P90.sub_mem hγ)
  exact (Measure.isProbabilityMeasure_map_iff (measurable_sample hγ s).aemeasurable).2 h1

theorem diskLaw_good (hγ : Subcritical γ) (hs : 0 < s) : ∀ᵐ d ∂diskLaw γ s, CircleLength d.2.2 s :=
  (ae_map_iff (measurable_sample hγ s).aemeasurable ((measurableSet_circleLength s).preimage measurable_snd.snd)).2
    ((below_good hγ hs).mono fun _ h => state_circle h)

/-- **U4.1-marking.** -/
theorem U4_1_marking_of : CriticalFK.S04.U4_1_marking := by
  refine ⟨LengthCoordinates_of, fun γ hγ s hs => ?_⟩
  have H := diskLaw_good hγ hs
  have hP := diskLaw_prob hγ s
  exact ⟨marking_identity hγ hs, H, split_eq hs H, fun t _ => ⟨prescribed_fst t, auxiliary_fst hs H t⟩, tonelli hs H⟩

end CriticalFK.P91
