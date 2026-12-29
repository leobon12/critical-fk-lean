import CriticalFK.P32RecordIndex
import CriticalFK.P32CauchyCoordinates
import CriticalFK.P32Overshoot

/-! The closed time range of Cauchy records has the half-stable range law. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical
namespace CriticalFK.P32
namespace RangeLaw
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

lemma aemeasurable_decide {A : Set Ω} (hA : NullMeasurableSet A P) :
    AEMeasurable (fun ω => decide (ω ∈ A)) P := by
  let f : Ω → Bool := fun ω => decide (ω ∈ toMeasurable P A)
  have hf : Measurable f := by
    apply measurable_to_bool
    have he : f ⁻¹' {true} = toMeasurable P A := by ext ω; simp [f]
    rw [he]
    exact measurableSet_toMeasurable P A
  refine hf.aemeasurable.congr ?_
  filter_upwards [hA.toMeasurable_ae_eq] with ω hω
  simp only [f, hω]

lemma aemeasurable_rangeCode {T : ℝ≥0 → Ω → ℝ} (hT : MoT.Lev.IsLevy T P) :
    AEMeasurable (fun ω => closedSetCode (closure (range fun t => T t ω))) P :=
  AEMeasurable.of_eval fun q => aemeasurable_decide (RangeBounds.nullMeasurable_hit hT q.1 q.2)

lemma closure_coe (x : ℝ≥0 → ℝ≥0) :
    closure (range fun t => (x t : ℝ)) = NNReal.toReal '' closure (range x) := by
  rw [← NNReal.isometry_coe.isClosedEmbedding.closure_image_eq, ← range_comp]
  rfl

end RangeLaw
namespace CauchyRecords
open MoT.Lev RecordPath
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {X : ℝ≥0 → Ω → ℝ}

lemma time_range_law (hX : IsLevy X P) (hm : ∀ t, Measurable (X t))
    (hLaw : ∀ t, HasLaw (X t) (cauchyMeasure 0 (F04.cauchyTimeScale t)) P)
    (hpoint : ∀ a : ℝ, a ≠ 0 → ∀ᵐ ω ∂P, ∀ t, X t ω ≠ a) :
    HasHalfStableRangeLaw P (fun ω => NNReal.toReal '' recordTimes (path X ω)) := by
  obtain ⟨ℓ, hℓ⟩ := exists_half_localTime hX hm hLaw hpoint
  refine ⟨Ω, inferInstance, P, fun v ω => (invR (path ℓ ω) v : ℝ), inferInstance,
    hℓ.sub, ?_⟩
  apply IdentDistrib.symm
  apply IdentDistrib.of_ae_eq (RangeLaw.aemeasurable_rangeCode hℓ.sub.toIsLevy)
  filter_upwards [ae_good hX hm hLaw, hℓ.range] with ω hg hr
  rw [RangeLaw.closure_coe, hg.recordTimes_eq, hr]

end CauchyRecords

theorem cauchy_record_times {P : Measure PairPath} (hP : IsCauchyPairLaw P)
    (side up : Bool) :
    HasHalfStableRangeLaw P (fun w => NNReal.toReal '' recordTimes (oriented up (coordinate side w))) := by
  letI := hP.1
  exact CauchyRecords.time_range_law (CauchyCoordinates.levy_oriented hP side up)
    (CauchyCoordinates.measurable_oriented side up) (CauchyCoordinates.law_oriented hP side up)
    (fun a ha => CauchyCoordinates.oriented_avoids hP side up ha)

#print axioms cauchy_record_times
end CriticalFK.P32
