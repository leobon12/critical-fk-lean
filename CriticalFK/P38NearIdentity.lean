import CriticalFK.P38CollectionAction
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

/-! Uniform changes of coordinates act uniformly on collections and on their laws.
The matching retains every occurrence, including its multiplicity. -/

noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory
open scoped Classical

namespace CriticalFK.P38
open ST3

theorem loop_map_dist_le (f : Sphere ≃ₜ Sphere) {δ : ℝ} (hδ : 0 ≤ δ)
    (hf : ∀ x, dist x (f x) ≤ δ) (a : Loop) : dLoop a (a.map f) ≤ δ := by
  obtain ⟨η, rfl⟩ := Quot.exists_rep a
  change dLoop (loopOf η) ((loopOf η).map f) ≤ δ
  rw [loop_map_wellDefined, dLoop_loopOf]
  exact (P12.frechet_le_dist _ _).trans ((ContinuousMap.dist_le hδ).2 fun x => hf (η x))

theorem mapCollection_dist_le (f : Sphere ≃ₜ Sphere) {δ : ℝ} (hδ : 0 ≤ δ)
    (hf : ∀ x, dist x (f x) ≤ δ) (Γ : LoopCollection) :
    dist Γ (mapCollection f Γ) ≤ δ := by
  obtain ⟨e, he⟩ := mapCollection_spec f Γ
  let M : PartialMatching Γ (mapCollection f Γ) :=
    { source := univ
      target := univ
      equiv := (Equiv.Set.univ _).trans (e.trans (Equiv.Set.univ _).symm) }
  apply P12.epsilon_dist_le δ hδ
  refine ⟨M, ?_, ?_, ?_⟩
  · intro i
    change dLoop (occurrenceLoop i.val) (occurrenceLoop (e i.val)) ≤ δ
    rw [he]
    exact loop_map_dist_le f hδ hf _
  · intro i hi
    exact (hi (mem_univ i)).elim
  · intro i hi
    exact (hi (mem_univ i)).elim

theorem levyProkhorov_map_le {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] (μ : ProbabilityMeasure X) {f : X → X} (hf : Measurable f)
    {δ : ℝ} (hδ : 0 ≤ δ) (hd : ∀ x, dist x (f x) ≤ δ) :
    levyProkhorovDist (μ : Measure X) (μ.map f : Measure X) ≤ δ := by
  apply levyProkhorovDist_le_of_forall_le _ _ hδ
  intro ε B hε _
  rw [ProbabilityMeasure.toMeasure_map, Measure.map_apply hf Metric.isOpen_thickening.measurableSet]
  apply (measure_mono ?_).trans (le_add_right le_rfl)
  intro x hx
  exact Metric.mem_thickening_iff.2 ⟨x, hx,
    (show dist (f x) x ≤ δ by simpa only [dist_comm] using hd x).trans_lt hε⟩

theorem probability_tendsto_of_uniform_perturbation {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] [TopologicalSpace.SeparableSpace X]
    {μ : ℕ → ProbabilityMeasure X} {ν : ProbabilityMeasure X}
    (hμ : Tendsto μ atTop (𝓝 ν)) (f : ℕ → X → X)
    (hf : ∀ n, Measurable (f n)) (δ : ℕ → ℝ) (hδ : ∀ n, 0 ≤ δ n)
    (hd : ∀ n x, dist x (f n x) ≤ δ n) (ht : Tendsto δ atTop (𝓝 0)) :
    Tendsto (fun n => (μ n).map (f n)) atTop (𝓝 ν) := by
  let e := LevyProkhorov.probabilityMeasureHomeomorph (Ω := X)
  apply e.symm.continuous.continuousAt.tendsto.comp
  apply (e.continuous.continuousAt.tendsto.comp hμ).congr_dist
  apply squeeze_zero (fun _ => dist_nonneg) _ ht
  intro n
  exact levyProkhorov_map_le (μ n) (hf n) (hδ n) (hd n)

theorem collection_law_tendsto_of_uniform_coordinates
    {μ : ℕ → ProbabilityMeasure LoopCollection} {ν : ProbabilityMeasure LoopCollection}
    (hμ : Tendsto μ atTop (𝓝 ν)) (f : ℕ → Sphere ≃ₜ Sphere)
    (δ : ℕ → ℝ) (hδ : ∀ n, 0 ≤ δ n)
    (hd : ∀ n x, dist x (f n x) ≤ δ n) (ht : Tendsto δ atTop (𝓝 0)) :
    Tendsto (fun n => (μ n).map (mapCollection (f n))) atTop (𝓝 ν) := by
  let := collection_secondCountable
  exact probability_tendsto_of_uniform_perturbation hμ _
    (fun n => (mapCollection_continuous (f n)).measurable) δ hδ
    (fun n => mapCollection_dist_le (f n) (hδ n) (hd n)) ht

#print axioms mapCollection_dist_le
#print axioms probability_tendsto_of_uniform_perturbation
#print axioms collection_law_tendsto_of_uniform_coordinates

end CriticalFK.P38
