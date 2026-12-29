import CriticalFK.P1101Outline
import Mathlib.Topology.UniformSpace.UniformConvergence

noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint Function
open scoped Classical ENNReal
namespace CriticalFK.P1101

variable {X : Type} [MeasurableSpace X]

/-- Completeness of real event values and the uniform Cauchy estimate. -/
theorem uniformCompletion : UniformCompletion := by
  intro X _ μ _ hc
  have hlim (A : Set X) (hA : MeasurableSet A) :
      ∃ a : ℝ, Tendsto (fun n => (μ n A).toReal) atTop (𝓝 a) := by
    apply cauchySeq_tendsto_of_complete
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := hc ε hε
    exact ⟨N, fun n hn m hm => by
      rw [Real.dist_eq]
      exact (Lib.N25_2.le_tv hA).trans_lt (hN n hn m hm)⟩
  let f : Set X → ℝ := fun A => if hA : MeasurableSet A then (hlim A hA).choose else 0
  have hf (A : Set X) (hA : MeasurableSet A) :
      Tendsto (fun n => (μ n A).toReal) atTop (𝓝 (f A)) := by
    simpa only [f, dite_eq_left hA] using (hlim A hA).choose_spec
  refine ⟨f, fun ε hε => ?_⟩
  obtain ⟨N, hN⟩ := hc ε hε
  refine ⟨N, fun n hn A hA => ?_⟩
  apply le_of_tendsto ((tendsto_const_nhds.sub (hf A hA)).abs)
  filter_upwards [eventually_ge_atTop N] with m hm
  exact (Lib.N25_2.le_tv hA).trans (hN n hn m hm).le

variable {μ : ℕ → Measure X} {f : Set X → ℝ}

theorem UniformLimit.tendsto (h : UniformLimit μ f) {A : Set X}
    (hA : MeasurableSet A) : Tendsto (fun n => (μ n A).toReal) atTop (𝓝 (f A)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := h (ε / 2) (half_pos hε)
  exact ⟨N, fun n hn => by
    rw [Real.dist_eq]
    exact (hN n hn A hA).trans_lt (half_lt_self hε)⟩

theorem UniformLimit.nonneg (h : UniformLimit μ f) {A : Set X}
    (hA : MeasurableSet A) : 0 ≤ f A :=
  ge_of_tendsto (h.tendsto hA) (Eventually.of_forall fun _ => ENNReal.toReal_nonneg)

theorem UniformLimit.empty (h : UniformLimit μ f) : f ∅ = 0 := by
  have ht := h.tendsto MeasurableSet.empty
  simp only [measure_empty, ENNReal.toReal_zero] at ht
  exact tendsto_nhds_unique ht tendsto_const_nhds

variable [∀ n, IsFiniteMeasure (μ n)]

/-- Uniform event convergence allows an interchange with increasing unions. -/
theorem UniformLimit.iUnion (h : UniformLimit μ f) (A : ℕ → Set X)
    (hA : ∀ k, MeasurableSet (A k)) (hmono : Monotone A) :
    Tendsto (fun k => f (A k)) atTop (𝓝 (f (⋃ k, A k))) := by
  have hu : TendstoUniformly (fun n k => (μ n (A k)).toReal)
      (fun k => f (A k)) atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := h (ε / 2) (half_pos hε)
    filter_upwards [eventually_ge_atTop N] with n hn k
    rw [Real.dist_eq, abs_sub_comm]
    exact (hN n hn (A k) (hA k)).trans_lt (half_lt_self hε)
  apply hu.tendsto_of_eventually_tendsto (L := fun n => (μ n (⋃ k, A k)).toReal)
  · exact Eventually.of_forall fun n =>
      (ENNReal.continuousAt_toReal (measure_ne_top (μ n) _)).tendsto.comp
        (tendsto_measure_iUnion_atTop hmono)
  · exact h.tendsto (MeasurableSet.iUnion hA)

/-- Finite disjoint unions commute with the event limit. -/
theorem UniformLimit.biUnion_finset (h : UniformLimit μ f) (A : ℕ → Set X)
    (hA : ∀ k, MeasurableSet (A k)) (hd : Pairwise (Disjoint on A)) (s : Finset ℕ) :
    f (⋃ k ∈ s, A k) = ∑ k ∈ s, f (A k) := by
  have ht := tendsto_finsetSum s (fun k _ => h.tendsto (hA k))
  apply tendsto_nhds_unique (h.tendsto (s.measurableSet_biUnion (fun k _ => hA k)))
  convert ht using 1
  ext n
  exact measureReal_biUnion_finset (hd.set_pairwise s) (fun k _ => hA k)
    (fun k _ => measure_ne_top (μ n) (A k))

/-- A uniform limit of finite measures remains countably additive. -/
theorem uniformRealization : UniformRealization := by
  intro X _ μ _ f hf
  have hsum {A : ℕ → Set X} (hA : ∀ k, MeasurableSet (A k))
      (hd : Pairwise (Disjoint on A)) :
      ENNReal.ofReal (f (⋃ k, A k)) = ∑' k, ENNReal.ofReal (f (A k)) := by
    let B : ℕ → Set X := fun n => ⋃ k ∈ Finset.range n, A k
    have hB (n : ℕ) : MeasurableSet (B n) :=
      (Finset.range n).measurableSet_biUnion (fun k _ => hA k)
    have hmono : Monotone B := by
      intro n m hnm
      exact biUnion_subset_biUnion_left (Finset.range_mono hnm)
    have hU : (⋃ n, B n) = ⋃ k, A k := by
      ext x
      simp only [B, mem_iUnion, Finset.mem_range]
      constructor
      · rintro ⟨n, k, hk, hx⟩
        exact ⟨k, hx⟩
      · rintro ⟨k, hx⟩
        exact ⟨k + 1, k, Nat.lt_succ_self k, hx⟩
    have ht := hf.iUnion B hB hmono
    rw [hU] at ht
    have hs : Tendsto (fun n => ∑ k ∈ Finset.range n, f (A k)) atTop
        (𝓝 (f (⋃ k, A k))) := by
      simpa only [B, hf.biUnion_finset A hA hd] using ht
    have he := ENNReal.continuous_ofReal.tendsto (f (⋃ k, A k)) |>.comp hs
    have he' : Tendsto (fun n => ∑ k ∈ Finset.range n, ENNReal.ofReal (f (A k)))
        atTop (𝓝 (ENNReal.ofReal (f (⋃ k, A k)))) := by
      simpa only [Function.comp_def,
        ENNReal.ofReal_sum_of_nonneg (fun k _ => hf.nonneg (hA k))] using he
    exact (ENNReal.hasSum_iff_tendsto_nat _).2 he' |>.tsum_eq.symm
  let ν : Measure X := Measure.ofMeasurable (fun A _ => ENNReal.ofReal (f A))
    (by rw [hf.empty, ENNReal.ofReal_zero]) (fun _ hA hd => hsum hA hd)
  have he (A : Set X) (hA : MeasurableSet A) : ν A = ENNReal.ofReal (f A) :=
    Measure.ofMeasurable_apply A hA
  refine ⟨ν, ⟨by rw [he univ MeasurableSet.univ]; exact ENNReal.ofReal_lt_top⟩, ?_⟩
  intro A hA
  rw [he A hA, ENNReal.toReal_ofReal (hf.nonneg hA)]

#print axioms uniformCompletion
#print axioms uniformRealization
end CriticalFK.P1101
