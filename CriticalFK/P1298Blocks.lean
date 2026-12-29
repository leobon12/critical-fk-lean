import CriticalFK.P1298Fibre

/-! The integers of every block of a separable chart lie in its exact local fibre. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P1298
open I01

theorem local_row_retained {n : ℕ} (l : ReferenceLayout n)
    (a : ReferenceRaw l.sweeps.length l.chunks.length) (q : SlotRowQuery) (z : ℤ)
    (h : localRetainedRow l a q.kind = some z) : q.isRetainedCoordinate = true := by
  cases q <;> simp_all [localRetainedRow, SlotRowQuery.kind, SlotRowQuery.isRetainedCoordinate]

/-- Free retained coordinates solve the local fibre for every raw stage. -/
theorem local_fibre_nonempty (c : FiniteChartCode) (hc : c.Separable) (b : Fin c.blocks)
    (a : ReferenceRaw (compiledLayout c b).sweeps.length (compiledLayout c b).chunks.length) :
    (localReferenceFiber (compiledProgram c).compile b (compiledLayout c b) a).Nonempty := by
  let p := (compiledProgram c).compile
  let v : F07.IntVec (c.dim b) := p.C (localDiscrepancy (compiledLayout c b) a) b + p.c b
  obtain ⟨y, hy⟩ := hc.2.2.1.1.1 b fun j =>
    (localRetainedRow (compiledLayout c b) a (p.rowKind b (firstPositions c b)[j])).getD 0 -
      v (firstPositions c b)[j]
  refine ⟨p.M y b + v, ?_, fun i z hz => ?_⟩
  · change p.M y b + v - v ∈ p.lattice b
    rw [add_sub_cancel_right]; exact ⟨y, rfl⟩
  · have hr := local_row_retained _ a c.rows[b][i] z hz
    have hm : i ∈ firstPositions c b := List.mem_filter.2 ⟨List.mem_finRange i, hr⟩
    obtain ⟨j, hj, hij⟩ := List.getElem_of_mem hm
    have h1 := congrFun hy ⟨j, hj⟩
    change p.M y b (firstPositions c b)[j] = (localRetainedRow (compiledLayout c b) a
      (p.rowKind b (firstPositions c b)[j])).getD 0 - v (firstPositions c b)[j] at h1
    rw [hij] at h1
    have h2 : localRetainedRow (compiledLayout c b) a (p.rowKind b i) = some z := hz
    rw [h2] at h1
    change p.M y b i + v i = z
    rw [h1]; simp

theorem reference_first {A O D : Type} [MeasurableSpace A] [MeasurableSpace O]
    [MeasurableSpace D] [Countable A] [Countable O] [MeasurableSingletonClass A]
    [MeasurableSingletonClass O] (r : S13.ReferenceRecipe A O D) (P : ℝ) (S : Set A) :
    S13.referenceExperiment r P {z | z.1.1 ∈ S} = S13.firstLaw r P S := by
  have : IsProbabilityMeasure (S13.firstLaw r P) := S13.normalizeOr_probability _ _
  have := S13.kernelOrZero_markov (S13.completionLaw r P) (measurable_of_countable _)
    (fun _ => S13.normalizeOr_probability _ _)
  have := S13.kernelOrZero_markov (fun z : A × O => S13.terminalLaw r z.2)
    (measurable_of_countable _) (fun _ => S13.normalizeOr_probability _ _)
  have h : (S13.referenceExperiment r P).fst.fst = S13.firstLaw r P := by
    rw [S13.referenceExperiment, Measure.fst_compProd, Measure.fst_compProd]
  rw [← h, Measure.fst_apply S.to_countable.measurableSet,
    Measure.fst_apply (measurable_fst S.to_countable.measurableSet)]
  rfl

theorem reference_completion {A O D : Type} [MeasurableSpace A] [MeasurableSpace O]
    [MeasurableSpace D] [Countable A] [Countable O] [MeasurableSingletonClass A]
    [MeasurableSingletonClass O] (r : S13.ReferenceRecipe A O D) (P : ℝ) (F : A → Set O)
    (h : ∀ a, S13.completionLaw r P a (F a) = 1) :
    S13.referenceExperiment r P {z | z.1.2 ∉ F z.1.1} = 0 := by
  have : IsProbabilityMeasure (S13.firstLaw r P) := S13.normalizeOr_probability _ _
  have := S13.kernelOrZero_markov (S13.completionLaw r P) (measurable_of_countable _)
    (fun _ => S13.normalizeOr_probability _ _)
  have := S13.kernelOrZero_markov (fun z : A × O => S13.terminalLaw r z.2)
    (measurable_of_countable _) (fun _ => S13.normalizeOr_probability _ _)
  have hm : MeasurableSet {z : A × O | z.2 ∉ F z.1} := (Set.to_countable _).measurableSet
  have h1 : (S13.referenceExperiment r P).fst {z : A × O | z.2 ∉ F z.1} = 0 := by
    rw [S13.referenceExperiment, Measure.fst_compProd, Measure.compProd_apply hm]
    refine (lintegral_congr fun a => ?_).trans lintegral_zero
    rw [S13.kernelOrZero_apply _ (measurable_of_countable _)]
    have : IsProbabilityMeasure (S13.completionLaw r P a) := S13.normalizeOr_probability _ _
    exact (prob_compl_eq_zero_iff (F a).to_countable.measurableSet).2 (h a)
  rwa [Measure.fst_apply hm] at h1

/-- Every block atom lies in its exact local fibre. -/
theorem blocks_supported (c : FiniteChartCode) (hc : c.Separable) : BlocksSupported c := by
  intro P hP
  have := fun b => blockLaw_probability c b P
  have h : ∀ᵐ a ∂(Measure.pi fun b => referenceBlockLaw c b P), a ∈ supported c := by
    refine ae_all_iff.2 fun b => ?_
    refine (Measure.quasiMeasurePreserving_eval (μ := fun b => referenceBlockLaw c b P) b).ae
      (p := fun z : BlockAtom c b => z.1.2 ∈ localReferenceFiber (compiledProgram c).compile b
        (compiledLayout c b) z.1.1) ?_
    rw [ae_iff]
    exact reference_completion (chartReferenceRecipe c b) P _ fun a =>
      (P309.D7_14_fiber_of _ _ (local_fibre_nonempty c hc b a) P 1 (by linarith) one_pos _).2.2.2
  exact h

end CriticalFK.P1298
