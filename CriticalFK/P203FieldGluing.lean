import CriticalFK.P203FieldCoordinates
import IGBlueprint.Lib.N21_2SequenceUnique

/-! Compatible local field classes with the whole-plane marginal laws glue
measurably on their original sample space. The result is a distribution class,
not a family of unrelated test values. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal

namespace CriticalFK.P203
open S10

theorem measurable_local_part {U V : Window} (hVU : V ≤ U)
    (hU : (points U).Nonempty) :
    Measurable (fun J : LocalAuxiliaryField U => J.part V) := by
  let : Fact (points U).Nonempty := ⟨hU⟩
  exact (Lib.N21_2Fin.measurable_reduce _).comp
    ((Lib.N25_2.measurable_restrictField hVU).comp
      (Lib.N21_2Fin.measurable_rep commonPeriod_pos))

theorem glue_local_fields {Ω : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : Ω → ∀ n, LocalAuxiliaryField (fieldBall n)) (hF : Measurable F)
    (hcompat : ∀ᵐ ω ∂μ, ∀ n m, n ≤ m → (F ω m).part (fieldBall n) = F ω n)
    (hlaw : ∀ n, μ.map (fun ω => F ω n) =
      auxiliaryLaw.map (localField (fieldBall n))) :
    ∃ f : Ω → AuxiliaryField, Measurable f ∧ μ.map f = auxiliaryLaw ∧
      ∀ᵐ ω ∂μ, ∀ n, localField (fieldBall n) (f ω) = F ω n := by
  let (n : ℕ) : StandardBorelSpace (LocalAuxiliaryField (fieldBall n)) :=
    local_auxiliary_standardBorel _ (fieldBall_nonempty n)
  have hset : MeasurableSet {x : ∀ n, LocalAuxiliaryField (fieldBall n) |
      ∀ n m, n ≤ m → (x m).part (fieldBall n) = x n} := by
    simp only [Set.ofPred_forall]
    refine MeasurableSet.iInter fun n => MeasurableSet.iInter fun m => ?_
    by_cases h : n ≤ m
    · have he : MeasurableSet {x : ∀ k, LocalAuxiliaryField (fieldBall k) |
          (x m).part (fieldBall n) = x n} := measurableSet_eq_fun
            ((measurable_local_part (fieldBall_mono h) (fieldBall_nonempty m)).comp
              (measurable_pi_apply m)) (measurable_pi_apply n)
      simpa [h] using he
    · simp [h]
  have he : μ.map F = auxiliaryLaw.map fieldCoordinates := by
    apply Lib.N21_2.compatible_sequence_unique
      (r := fun n m (J : LocalAuxiliaryField (fieldBall m)) => J.part (fieldBall n))
    · intro n m h
      exact measurable_local_part (fieldBall_mono h) (fieldBall_nonempty m)
    · exact (ae_map_iff hF.aemeasurable hset).mpr hcompat
    · exact (ae_map_iff measurable_fieldCoordinates.aemeasurable hset).mpr
        (ae_of_all _ fieldCoordinates_compatible)
    · intro n
      rw [Measure.map_map (measurable_pi_apply n) hF,
        Measure.map_map (measurable_pi_apply n) measurable_fieldCoordinates]
      exact hlaw n
  refine ⟨fieldDecode ∘ F, measurable_fieldDecode.comp hF, ?_, ?_⟩
  · rw [← Measure.map_map measurable_fieldDecode hF, he,
      Measure.map_map measurable_fieldDecode measurable_fieldCoordinates]
    have hd : fieldDecode ∘ fieldCoordinates = id := funext fieldDecode_coordinates
    rw [hd, Measure.map_id]
  · have hrange : ∀ᵐ x ∂auxiliaryLaw.map fieldCoordinates,
        x ∈ range fieldCoordinates :=
      (ae_map_iff measurable_fieldCoordinates.aemeasurable
        fieldCoordinates_embedding.measurableSet_range).mpr
          (ae_of_all _ fun J => ⟨J, rfl⟩)
    rw [← he] at hrange
    filter_upwards [ae_of_ae_map hF.aemeasurable hrange] with ω hω
    obtain ⟨J, hJ⟩ := hω
    intro n
    change fieldCoordinates (fieldDecode (F ω)) n = F ω n
    rw [← hJ, fieldDecode_coordinates]

end CriticalFK.P203
