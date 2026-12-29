import CriticalFK.P1102Filter
import IGBlueprint.Lib.N22_1TiltMarginal

noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal

namespace CriticalFK.P1102
open S10 P1023

/-- Total-variation limits of observed finite laws lift to the same source
space, retaining every common almost-sure source property. -/
theorem lift_tv_limit {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : ℕ → Measure X) [∀ n, IsFiniteMeasure (μ n)]
    (f : X → Y) (hf : Measurable f) (ν : Measure Y) [IsProbabilityMeasure ν]
    (hν : Tendsto (fun n => tv ((μ n).map f) ν) atTop (𝓝 0))
    (G : X → Prop) (hG : ∀ n, ∀ᵐ x ∂μ n, G x) :
    ∃ Q : Measure X, IsProbabilityMeasure Q ∧ Q.map f = ν ∧ ∀ᵐ x ∂Q, G x := by
  obtain ⟨M, hM, hsM, hMs⟩ :=
    exists_isFiniteMeasure_absolutelyContinuous (Measure.sum μ)
  letI := hM
  have hac (n : ℕ) : (μ n).map f ≪ M.map f :=
    ((Measure.le_sum μ n).absolutelyContinuous.trans hsM).map hf
  have hνM : ν ≪ M.map f := by
    apply Measure.AbsolutelyContinuous.mk
    intro A hA hzero
    have hn : ∀ n, ((μ n).map f A).toReal = 0 := fun n => by
      rw [hac n hzero, ENNReal.toReal_zero]
    have ht := P203.tendsto_measure_real_of_tv _ _ hν hA
    simp only [hn] at ht
    have he : (ν A).toReal = 0 := tendsto_nhds_unique ht tendsto_const_nhds
    simpa only [ENNReal.ofReal_toReal (measure_ne_top ν A), ENNReal.ofReal_zero]
      using congrArg ENNReal.ofReal he
  let Q := M.withDensity (ν.rnDeriv (M.map f) ∘ f)
  have hQ : IsProbabilityMeasure Q ∧ Q.map f = ν ∧ Q ≪ M :=
    Lib.N22_1.tilt_to_observation hf hνM
  exact ⟨Q, hQ.1, hQ.2.1, hQ.2.2.ae_le (hMs.ae_le (Measure.ae_sum_iff.2 hG))⟩

theorem LocalLift_of : LocalLift := by
  intro hF p ρ hρ n
  let μ (R : ℕ) : Measure (LocalState n) :=
    (P203.mixedDiskSamples p (R + n)).map (diskListReadout (R + n) n)
  have hle (R : ℕ) : n ≤ R + n := Nat.le_add_left n R
  have hread (R : ℕ) := measurable_diskListReadout (hle R)
  letI := P206.wall_standardBorel
  letI := P203.local_auxiliary_standardBorel _ (P203.fieldBall_nonempty n)
  haveI (R : ℕ) : IsProbabilityMeasure (P203.mixedDiskSamples p (R + n)) :=
    P203.mixedDiskSamples_probability hF p (R + n)
  haveI (R : ℕ) : IsProbabilityMeasure (μ R) :=
    (Measure.isProbabilityMeasure_map_iff (hread R).aemeasurable).2 inferInstance
  have hm (R : ℕ) : (μ R).map (stateObservation n) =
      P203.mixedDiskLocalLaw p (R + n) n := by
    change ((P203.mixedDiskSamples p (R + n)).map
      (diskListReadout (R + n) n)).map (stateObservation n) = _
    rw [Measure.map_map (measurable_stateObservation n) (hread R),
      observation_diskListReadout]
    rfl
  have hg (R : ℕ) : ∀ᵐ x ∂μ R, StateGood p n x := by
    letI : StandardBorelSpace (Fld (P203.fieldBall (R + n))) :=
      LQGMetric.standardBorelSpace_distOn _
    apply Lib.N78_MxpB.ae_map_of_ae_image _ _ (hread R).aemeasurable
    exact (P203.mixedDiskSamples_valid hF p (R + n)).mono fun x hx =>
      diskListReadout_good hx
  apply lift_tv_limit μ (stateObservation n) (measurable_stateObservation n)
    (ρ n) ?_ (StateGood p n) hg
  simp only [hm]
  exact (hρ n).comp (tendsto_atTop_mono (fun R => Nat.le_add_right R n) tendsto_id)

#print axioms LocalLift_of

end CriticalFK.P1102
