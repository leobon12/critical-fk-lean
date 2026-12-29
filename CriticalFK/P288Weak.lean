import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Topology.ContinuousMap.Bounded.Basic

/-! P288, 21: convergence in probability of countably many observables gives weak convergence of all of them together. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory TopologicalSpace
open scoped NNReal ENNReal BoundedContinuousFunction

namespace CriticalFK.P288

theorem weak_of_prob {Z ι S : Type} [MeasurableSpace Z] {Q : Measure Z} [IsProbabilityMeasure Q] [Countable ι] [PseudoMetricSpace S] [SecondCountableTopology S]
    [MeasurableSpace S] [BorelSpace S] {Fn : ℕ → ι → Z → S} {F : ι → Z → S} (hFn : ∀ n i, Measurable (Fn n i))
    (h : ∀ i, ∀ η > (0 : ℝ), ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, Q {z | η < dist (Fn n i z) (F i z)} ≤ ENNReal.ofReal ε) (φ : (ι → S) →ᵇ ℝ) :
    Tendsto (fun n => ∫ z, φ (fun i => Fn n i z) ∂Q) atTop (𝓝 (∫ z, φ (fun i => F i z) ∂Q)) := by
  obtain ⟨c, hc⟩ := exists_injective_nat ι
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  have h1 : ∀ j : ℕ, ∃ m, ∀ i, c i ≤ j → Q {z | (1 / 2 : ℝ) ^ j < dist (Fn (ns m) i z) (F i z)} ≤ ENNReal.ofReal ((1 / 2) ^ j) := fun j => by
    have hf : {i | c i ≤ j}.Finite := (finite_Iic j).preimage hc.injOn
    have h2 := (hf.eventually_all (l := atTop) (p := fun i n => Q {z | (1 / 2 : ℝ) ^ j < dist (Fn n i z) (F i z)} ≤ ENNReal.ofReal ((1 / 2) ^ j))).2
      fun i _ => h i _ (by positivity) _ (by positivity)
    exact (hns.eventually h2).exists
  choose ms hms using h1
  refine ⟨ms, ?_⟩
  have h3 : ∀ᵐ z ∂Q, ∀ i, Tendsto (fun j => Fn (ns (ms j)) i z) atTop (𝓝 (F i z)) := ae_all_iff.2 fun i => by
    have hs : ∑' j, Q {z | c i ≤ j ∧ (1 / 2 : ℝ) ^ j < dist (Fn (ns (ms j)) i z) (F i z)} ≠ ⊤ := by
      refine ne_top_of_le_ne_top (b := ∑' j : ℕ, ENNReal.ofReal ((1 / 2) ^ j)) ?_ (ENNReal.tsum_le_tsum fun j => ?_)
      · rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) (summable_geometric_of_lt_one (by norm_num) (by norm_num))]
        exact ENNReal.ofReal_ne_top
      · by_cases hj : c i ≤ j
        · exact (measure_mono fun z hz => hz.2).trans (hms j i hj)
        · have : {z | c i ≤ j ∧ (1 / 2 : ℝ) ^ j < dist (Fn (ns (ms j)) i z) (F i z)} = ∅ := by ext z; exact ⟨fun h => hj h.1, fun h => h.elim⟩
          rw [this, measure_empty]; exact zero_le
    filter_upwards [ae_eventually_notMem hs] with z hz
    refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero' (.of_forall fun n => dist_nonneg) ?_
      (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)))
    filter_upwards [hz, eventually_ge_atTop (c i)] with j h4 h5
    exact not_lt.1 fun h6 => h4 ⟨h5, h6⟩
  refine tendsto_integral_of_dominated_convergence (fun _ => ‖φ‖) (fun j => ?_) (integrable_const _) (fun j => .of_forall fun z => φ.norm_coe_le_norm _) ?_
  · exact (φ.continuous.measurable.comp (Measurable.of_eval fun i => hFn _ i)).aestronglyMeasurable
  · exact h3.mono fun z hz => (φ.continuous.tendsto _).comp (tendsto_pi_nhds.2 hz)

end CriticalFK.P288
