import CriticalFK.P163ObservationProducts
import CriticalFK.P163SupportedTests
import Mathlib.Data.Finset.Max

/-! Mixed moments of surviving prefix observations. Every nonconstant
moment is supported in the positive box of its latest active observation. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology Classical
namespace CriticalFK.P163
open S08
attribute [local instance] vectorMetric

lemma observation_moment_limit_nonempty (h1 : S08.E5_1) (h2 : S08.L5_10e)
    (h3 : S07.L5_1) (h4 : S08.L5_10b)
    {P : ℕ → ℝ} {b : ℕ → SideLengths} {z : ℝ × ℝ} (hs : ConvergingStarts P b z)
    {ι : Type*} [DecidableEq ι] [Countable ι] {I : Finset ι} (hI : I.Nonempty)
    (h : ι → ℝ≥0) (δ M : ι → ℝ) (hd : ∀ i, 0 < δ i) (hM : ∀ i, δ i < M i)
    (F : ι → VectorPath → ℝ) (hF : ∀ i, Continuous (F i))
    (hB : ∀ i x, F i x ∈ Icc 0 1)
    (hS : ∀ i x, F i x ≠ 0 → CompactSurvival (h i) (δ i) (M i) x)
    (k : ι → ℕ) (hk : ∀ i ∈ I, k i ≠ 0) :
    Tendsto (fun n => ∫ w, ∏ i ∈ I,
      peelingObservation (P n) (b n) (h i) (F i) w ^ k i ∂peelingSequenceLaw (b n))
      atTop (𝓝 (∫ v, ∏ i ∈ I, cornerObservation (h i) (F i) v ^ k i ∂S07.cornerLaw z)) := by
  obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image I h hI
  simp_rw [peelingObservation_prod F k hj (hk j hj) hmax (hs.1 _),
    cornerObservation_prod F k hj (hk j hj) hmax,
    integral_peelingObservation h4 (hs.1 _) _ _
      (measurable_jointTest I h (fun i => (hF i).measurable) k),
    integral_cornerObservation _ _
      (measurable_jointTest I h (fun i => (hF i).measurable) k)]
  apply supported_test_limit h1 h2 h3 hs (hd j) (hM j)
    (fun _ => measurable_jointTest I h (fun i => (hF i).measurable) k)
    (measurable_jointTest I h (fun i => (hF i).measurable) k)
    (B := 1)
  · intro n p
    rw [Real.norm_eq_abs, abs_of_nonneg (jointTest_mem I h hB k p).1]
    exact (jointTest_mem I h hB k p).2
  · exact fun _ _ hp => jointTest_support hj (hk j hj) (hS j) hp
  · exact fun _ hp => jointTest_support hj (hk j hj) (hS j) hp
  · filter_upwards [ae_all_iff.mpr (fun i : ι =>
      rawStopped_ae_stop_continuous h3 z (h j) (h i))] with x hx
    intro y hy
    apply tendsto_finsetProd
    intro i hi
    exact (((hF i).continuousAt.tendsto.comp (hx i).tendsto).comp hy).pow (k i)

theorem observation_moment_limit (h1 : S08.E5_1) (h2 : S08.L5_10e)
    (h3 : S07.L5_1) (h4 : S08.L5_10b)
    {P : ℕ → ℝ} {b : ℕ → SideLengths} {z : ℝ × ℝ} (hs : ConvergingStarts P b z)
    {ι : Type*} [DecidableEq ι] [Countable ι] (I : Finset ι)
    (h : ι → ℝ≥0) (δ M : ι → ℝ) (hd : ∀ i, 0 < δ i) (hM : ∀ i, δ i < M i)
    (F : ι → VectorPath → ℝ) (hF : ∀ i, Continuous (F i))
    (hB : ∀ i x, F i x ∈ Icc 0 1)
    (hS : ∀ i x, F i x ≠ 0 → CompactSurvival (h i) (δ i) (M i) x)
    (k : ι → ℕ) :
    Tendsto (fun n => ∫ w, ∏ i ∈ I,
      peelingObservation (P n) (b n) (h i) (F i) w ^ k i ∂peelingSequenceLaw (b n))
      atTop (𝓝 (∫ v, ∏ i ∈ I, cornerObservation (h i) (F i) v ^ k i ∂S07.cornerLaw z)) := by
  let J := I.filter (fun i => k i ≠ 0)
  have he : ∀ a : ι → ℝ, (∏ i ∈ I, a i ^ k i) = ∏ i ∈ J, a i ^ k i := by
    intro a
    symm
    apply Finset.prod_subset (Finset.filter_subset _ _)
    intro i hi hn
    have hk : k i = 0 := by simpa [J, hi] using hn
    simp [hk]
  simp_rw [he]
  by_cases hJ : J.Nonempty
  · exact observation_moment_limit_nonempty h1 h2 h3 h4 hs hJ h δ M hd hM F hF hB hS k
      (fun i hi => (Finset.mem_filter.mp hi).2)
  · have hz : z ∈ F04.positiveQuadrant := ⟨hs.2.2.1, hs.2.2.2.1⟩
    have := (h3.2 z hz).1.1
    have hp : ∀ n, IsProbabilityMeasure (peelingSequenceLaw (b n)) :=
      fun n => (h4.2.2.1 (b n)).1
    letI := hp
    simp only [Finset.not_nonempty_iff_eq_empty.mp hJ, Finset.prod_empty,
      integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, smul_eq_mul, mul_one]
    exact tendsto_const_nhds

#print axioms observation_moment_limit
end CriticalFK.P163
