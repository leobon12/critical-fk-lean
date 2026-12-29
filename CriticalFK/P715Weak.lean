import CriticalFK.S09DefsComparison
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.MetricSpace.ThickenedIndicator

/-! P715: weak convergence from lower bounds by finite sums and total masses, and its form
which is uniform over all closed sets of a compact space. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal
namespace CriticalFK.P715

section
variable {Y : Type*} [MetricSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]

omit [CompactSpace Y] in
theorem integrable_unit {μ : Measure Y} [IsFiniteMeasure μ] {f : Y → ℝ} (hf : Continuous f)
    (h0 : ∀ y, 0 ≤ f y) (h1 : ∀ y, f y ≤ 1) : Integrable f μ :=
  Integrable.of_bound hf.measurable.aestronglyMeasurable 1
    (Eventually.of_forall fun y => by rw [Real.norm_eq_abs, abs_of_nonneg (h0 y)]; exact h1 y)

omit [CompactSpace Y] in
/-- A lower bound for one test function. -/
theorem test_lower {X : ℕ → Measure Y} {ν : Measure Y} {κ : ℕ → ℕ → Measure Y} {lam : ℕ → Measure Y}
    (hX : ∀ n, IsFiniteMeasure (X n)) (hν : IsFiniteMeasure ν)
    (hle : ∀ I : Finset ℕ, ∀ᶠ n in atTop, ∑ i ∈ I, κ n i ≤ X n)
    (hκ : ∀ i, S09.FiniteWeakly (fun n => κ n i) (lam i)) (hs : ν = Measure.sum lam)
    {f : Y → ℝ} (hf : Continuous f) (h0 : ∀ y, 0 ≤ f y) (h1 : ∀ y, f y ≤ 1) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n in atTop, ∫ y, f y ∂ν - η < ∫ y, f y ∂X n := by
  have hI := integrable_unit (μ := ν) hf h0 h1
  have hsum : HasSum (fun i => ∫ y, f y ∂lam i) (∫ y, f y ∂ν) := by
    rw [hs] at hI ⊢; exact hasSum_integral_measure hI
  obtain ⟨I, hI⟩ := (hsum.eventually (lt_mem_nhds (sub_lt_self _ (half_pos hη)))).exists
  have hb : Bornology.IsBounded (range f) :=
    (Metric.isBounded_Icc (0 : ℝ) 1).subset (range_subset_iff.2 fun y => ⟨h0 y, h1 y⟩)
  have ht : Tendsto (fun n => ∑ i ∈ I, ∫ y, f y ∂κ n i) atTop (𝓝 (∑ i ∈ I, ∫ y, f y ∂lam i)) :=
    tendsto_finsetSum I fun i _ => (hκ i).2.2 f hf hb
  filter_upwards [hle I, ht.eventually (lt_mem_nhds (sub_lt_self _ (half_pos hη)))] with n hn hn'
  have := hX n
  have hfin (i : ℕ) : IsFiniteMeasure (κ n i) := (hκ i).1 n
  have h2 : ∑ i ∈ I, ∫ y, f y ∂κ n i ≤ ∫ y, f y ∂X n := by
    rw [← integral_finsetSum_measure fun i _ => integrable_unit hf h0 h1]
    exact integral_mono_measure hn (Eventually.of_forall h0) (integrable_unit hf h0 h1)
  linarith

omit [CompactSpace Y] in
/-- Lower bounds by finite sums and convergence of the total mass give convergence. -/
theorem test_tendsto {X : ℕ → Measure Y} {ν : Measure Y} {κ : ℕ → ℕ → Measure Y} {lam : ℕ → Measure Y}
    (hX : ∀ n, IsFiniteMeasure (X n)) (hν : IsFiniteMeasure ν)
    (hle : ∀ I : Finset ℕ, ∀ᶠ n in atTop, ∑ i ∈ I, κ n i ≤ X n)
    (hκ : ∀ i, S09.FiniteWeakly (fun n => κ n i) (lam i)) (hs : ν = Measure.sum lam)
    (hm : Tendsto (fun n => (X n univ).toReal) atTop (𝓝 (ν univ).toReal))
    {f : Y → ℝ} (hf : Continuous f) (h0 : ∀ y, 0 ≤ f y) (h1 : ∀ y, f y ≤ 1) :
    Tendsto (fun n => ∫ y, f y ∂X n) atTop (𝓝 (∫ y, f y ∂ν)) := by
  apply Metric.tendsto_nhds.2
  intro η hη
  have hg : Continuous fun y => 1 - f y := continuous_const.sub hf
  filter_upwards [test_lower hX hν hle hκ hs hf h0 h1 (half_pos hη),
    test_lower hX hν hle hκ hs hg (fun y => sub_nonneg.2 (h1 y)) (fun y => sub_le_self _ (h0 y))
      (half_pos hη), Metric.tendsto_nhds.1 hm _ (half_pos hη)] with n ha hb hc
  have := hX n
  have e (μ : Measure Y) [IsFiniteMeasure μ] : ∫ y, (1 - f y) ∂μ = (μ univ).toReal - ∫ y, f y ∂μ := by
    rw [integral_sub (integrable_const _) (integrable_unit hf h0 h1)]
    simp [Measure.real]
  rw [e, e] at hb
  rw [Real.dist_eq, abs_lt] at hc ⊢
  constructor <;> linarith [hc.1, hc.2]

omit [CompactSpace Y] in
theorem set_bounds {μ : Measure Y} [IsFiniteMeasure μ] {f : Y → ℝ} (hf : Continuous f)
    (h0 : ∀ y, 0 ≤ f y) (h1 : ∀ y, f y ≤ 1) {S U : Set Y} (hS : MeasurableSet S) (hU : MeasurableSet U)
    (hfS : ∀ y ∈ S, f y = 1) (hfU : ∀ y ∉ U, f y = 0) :
    μ.real S ≤ ∫ y, f y ∂μ ∧ ∫ y, f y ∂μ ≤ μ.real U := by
  have hi := integrable_unit (μ := μ) hf h0 h1
  constructor
  · rw [← integral_indicator_one hS]
    refine integral_mono ((integrable_const (1 : ℝ)).indicator hS) hi fun y => ?_
    by_cases hy : y ∈ S
    · simp [hy, hfS y hy]
    · simpa [hy] using h0 y
  · rw [← integral_indicator_one hU]
    refine integral_mono hi ((integrable_const (1 : ℝ)).indicator hU) fun y => ?_
    by_cases hy : y ∈ U
    · simpa [hy] using h1 y
    · simp [hy, hfU y hy]

/-- Convergence on test functions is uniform over all closed sets, up to a thickening. -/
theorem uniform_closed {X : ℕ → Measure Y} {ν : Measure Y}
    (hX : ∀ n, IsFiniteMeasure (X n)) (hν : IsFiniteMeasure ν)
    (h : ∀ f : Y → ℝ, Continuous f → (∀ y, 0 ≤ f y) → (∀ y, f y ≤ 1) →
      Tendsto (fun n => ∫ y, f y ∂X n) atTop (𝓝 (∫ y, f y ∂ν))) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ S : Set Y, IsClosed S →
      X n S ≤ ν (Metric.thickening ε S) + ENNReal.ofReal ε ∧
      ν S ≤ X n (Metric.thickening ε S) + ENNReal.ofReal ε := by
  classical
  obtain ⟨t, -, htf, ht⟩ := finite_cover_balls_of_compact (isCompact_univ (X := Y))
    (show 0 < ε / 4 by positivity)
  let E (A : Set Y) : Set Y := ⋃ a ∈ A, Metric.ball a (ε / 4)
  let f (A : Set Y) (y : Y) : ℝ := thickenedIndicator (half_pos hε) (E A) y
  have hf (A : Set Y) : Continuous (f A) :=
    NNReal.continuous_coe.comp (thickenedIndicator (half_pos hε) (E A)).continuous
  have h0 (A : Set Y) (y : Y) : 0 ≤ f A y := NNReal.coe_nonneg _
  have h1 (A : Set Y) (y : Y) : f A y ≤ 1 := by
    exact_mod_cast thickenedIndicator_le_one (half_pos hε) (E A) y
  have hall : ∀ᶠ n in atTop, ∀ A ∈ {A | A ⊆ t}, dist (∫ y, f A y ∂X n) (∫ y, f A y ∂ν) < ε :=
    (eventually_all_finite htf.finite_subsets).2 fun A _ =>
      Metric.tendsto_nhds.1 (h (f A) (hf A) (h0 A) (h1 A)) ε hε
  filter_upwards [hall] with n hn S hS
  let A : Set Y := {a ∈ t | (Metric.ball a (ε / 4) ∩ S).Nonempty}
  have hSE : S ⊆ E A := by
    intro y hy
    obtain ⟨a, ha, hya⟩ := mem_iUnion₂.1 (ht (mem_univ y))
    exact mem_iUnion₂.2 ⟨a, ⟨ha, y, hya, hy⟩, hya⟩
  have hET : Metric.thickening (ε / 2) (E A) ⊆ Metric.thickening ε S := by
    intro x hx
    obtain ⟨y, hy, hxy⟩ := Metric.mem_thickening_iff.1 hx
    obtain ⟨a, ⟨-, s, hs, hsS⟩, hya⟩ := mem_iUnion₂.1 hy
    refine Metric.mem_thickening_iff.2 ⟨s, hsS, ?_⟩
    rw [Metric.mem_ball] at hs hya
    have := dist_triangle4 x y a s
    rw [dist_comm a s] at this
    linarith
  have hfS : ∀ y ∈ S, f A y = 1 := fun y hy => by
    change ((thickenedIndicator (half_pos hε) (E A) y : ℝ≥0) : ℝ) = 1
    rw [thickenedIndicator_one (half_pos hε) _ (hSE hy), NNReal.coe_one]
  have hfU : ∀ y ∉ Metric.thickening ε S, f A y = 0 := fun y hy => by
    change ((thickenedIndicator (half_pos hε) (E A) y : ℝ≥0) : ℝ) = 0
    rw [thickenedIndicator_zero (half_pos hε) _ (fun h => hy (hET h)), NNReal.coe_zero]
  have hU : MeasurableSet (Metric.thickening ε S) := Metric.isOpen_thickening.measurableSet
  have := hX n
  have b1 := set_bounds (μ := X n) (hf A) (h0 A) (h1 A) hS.measurableSet hU hfS hfU
  have b2 := set_bounds (μ := ν) (hf A) (h0 A) (h1 A) hS.measurableSet hU hfS hfU
  have hd := abs_lt.1 (Real.dist_eq _ _ ▸ hn A fun a ha => ha.1)
  have key {μ μ' : Measure Y} [IsFiniteMeasure μ] [IsFiniteMeasure μ'] {B C : Set Y}
      (h : μ.real B ≤ μ'.real C + ε) : μ B ≤ μ' C + ENNReal.ofReal ε := by
    rw [← ofReal_measureReal (μ := μ), ← ofReal_measureReal (μ := μ'),
      ← ENNReal.ofReal_add measureReal_nonneg hε.le]
    exact ENNReal.ofReal_le_ofReal h
  exact ⟨key (by linarith [b1.1, b2.2, hd.2]), key (by linarith [b2.1, b1.2, hd.1])⟩
end

#print axioms test_tendsto
#print axioms uniform_closed
end CriticalFK.P715
