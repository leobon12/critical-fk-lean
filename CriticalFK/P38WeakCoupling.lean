import CriticalFK.P38LocalAgreementClosed
import InteractingSLE.Foundations.Measure.Tightness

/-! Weak limits of couplings retain a uniform bound on an open bad event.
Applied to exact local discrepancy, this preserves every loop multiplicity. -/

noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory
open scoped Classical ENNReal

namespace CriticalFK.P38
open ST3

theorem collection_complete : CompleteSpace LoopCollection := by
  letI := P12.loop_complete
  have hz : P12.loopWeight.w
      (loopOf (ContinuousMap.const LoopCircle (OnePoint.infty : Sphere))) = 0 := by
    change (loopOf (ContinuousMap.const LoopCircle (OnePoint.infty : Sphere))).diameter = 0
    rw [Loop.diameter, trace_loopOf]
    change Metric.diam (range fun _ : LoopCircle => (OnePoint.infty : Sphere)) = 0
    rw [range_const, Metric.diam_singleton]
  letI := P12.config_complete _ hz
  exact P12.collectionIsometry.completeSpace

theorem tight_probability_sequence {X : Type*} [MetricSpace X] [CompleteSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    {μn : ℕ → ProbabilityMeasure X} {μ : ProbabilityMeasure X}
    (hμ : Tendsto μn atTop (𝓝 μ)) :
    IsTightMeasureSet (range fun n => (μn n : Measure X)) := by
  have hc : IsCompact (closure (range μn)) :=
    hμ.isCompact_insert_range.of_isClosed_subset isClosed_closure
      (hμ.isCompact_insert_range.isClosed.closure_subset_iff.2 (subset_insert _ _))
  refine (isTightMeasureSet_of_isCompact_closure hc).subset ?_
  rintro _ ⟨n, rfl⟩
  exact ⟨μn n, mem_range_self n, rfl⟩

theorem coupling_open_bound_of_tendsto
    {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    [CompleteSpace X] [CompleteSpace Y]
    [SecondCountableTopology X] [SecondCountableTopology Y]
    [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace X] [BorelSpace Y]
    {μn : ℕ → ProbabilityMeasure X} {νn : ℕ → ProbabilityMeasure Y}
    {μ : ProbabilityMeasure X} {ν : ProbabilityMeasure Y}
    (hμ : Tendsto μn atTop (𝓝 μ)) (hν : Tendsto νn atTop (𝓝 ν))
    {B : Set (X × Y)} (hB : IsOpen B) (ε : ℝ≥0∞)
    (hP : ∀ n, ∃ P : ProbabilityMeasure (X × Y),
      (P : Measure (X × Y)).map Prod.fst = μn n ∧
      (P : Measure (X × Y)).map Prod.snd = νn n ∧
      (P : Measure (X × Y)) B ≤ ε) :
    ∃ P : ProbabilityMeasure (X × Y),
      (P : Measure (X × Y)).map Prod.fst = μ ∧
      (P : Measure (X × Y)).map Prod.snd = ν ∧
      (P : Measure (X × Y)) B ≤ ε := by
  choose P h₁ h₂ hb using hP
  have ht : IsTightMeasureSet (range fun n => (P n : Measure (X × Y))) := by
    apply IsTightMeasureSet.prodMk
    · refine (tight_probability_sequence hμ).subset ?_
      rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
      exact ⟨n, (h₁ n).symm⟩
    · refine (tight_probability_sequence hν).subset ?_
      rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
      exact ⟨n, (h₂ n).symm⟩
  obtain ⟨Q, φ, hφ, hQ⟩ :=
    InteractingSLE.Prokhorov.exists_subseq_tendsto_of_isTightMeasureSet P ht
  refine ⟨Q, ?_, ?_, ?_⟩
  · have he : (fun n => (P (φ n)).map Prod.fst) = μn ∘ φ :=
      funext fun n => Subtype.ext (h₁ (φ n))
    have hl := (ProbabilityMeasure.continuous_map continuous_fst).tendsto Q |>.comp hQ
    change Tendsto (fun n => (P (φ n)).map Prod.fst) atTop (𝓝 (Q.map Prod.fst)) at hl
    rw [he] at hl
    exact congrArg (fun κ : ProbabilityMeasure X => (κ : Measure X))
      (tendsto_nhds_unique hl (hμ.comp hφ.tendsto_atTop))
  · have he : (fun n => (P (φ n)).map Prod.snd) = νn ∘ φ :=
      funext fun n => Subtype.ext (h₂ (φ n))
    have hl := (ProbabilityMeasure.continuous_map continuous_snd).tendsto Q |>.comp hQ
    change Tendsto (fun n => (P (φ n)).map Prod.snd) atTop (𝓝 (Q.map Prod.snd)) at hl
    rw [he] at hl
    exact congrArg (fun κ : ProbabilityMeasure Y => (κ : Measure Y))
      (tendsto_nhds_unique hl (hν.comp hφ.tendsto_atTop))
  · exact (ProbabilityMeasure.le_liminf_measure_open_of_tendsto hQ hB).trans
      (liminf_le_of_frequently_le (Frequently.of_forall fun n => hb (φ n)))

theorem local_coupling_of_tendsto
    {μn νn : ℕ → ProbabilityMeasure LoopCollection}
    {μ ν : ProbabilityMeasure LoopCollection}
    (hμ : Tendsto μn atTop (𝓝 μ)) (hν : Tendsto νn atTop (𝓝 ν))
    {U : Set Sphere} (hU : IsOpen U) (ε : ℝ≥0∞)
    (hP : ∀ n, ∃ P : ProbabilityMeasure (LoopCollection × LoopCollection),
      (P : Measure (LoopCollection × LoopCollection)).map Prod.fst = μn n ∧
      (P : Measure (LoopCollection × LoopCollection)).map Prod.snd = νn n ∧
      (P : Measure (LoopCollection × LoopCollection))
        {p | ∃ a : NonconstantLoop, a.val.trace ⊆ U ∧
          p.1.multiplicity a ≠ p.2.multiplicity a} ≤ ε) :
    ∃ P : ProbabilityMeasure (LoopCollection × LoopCollection),
      (P : Measure (LoopCollection × LoopCollection)).map Prod.fst = μ ∧
      (P : Measure (LoopCollection × LoopCollection)).map Prod.snd = ν ∧
      (P : Measure (LoopCollection × LoopCollection))
        {p | ∃ a : NonconstantLoop, a.val.trace ⊆ U ∧
          p.1.multiplicity a ≠ p.2.multiplicity a} ≤ ε := by
  letI := collection_complete
  letI := collection_secondCountable
  exact coupling_open_bound_of_tendsto hμ hν (isOpen_local_discrepancy hU) ε hP

#print axioms local_coupling_of_tendsto

end CriticalFK.P38
