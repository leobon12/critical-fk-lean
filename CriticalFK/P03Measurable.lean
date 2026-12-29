import CriticalFK.P03Definitions
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

noncomputable section
open Set Filter Topology MeasureTheory
namespace CriticalFK.P03

theorem distanceEntries_injective {S : Type*} [TopologicalSpace S]
    (a : ℕ → S) (ha : DenseRange a) : Function.Injective (distanceEntries a) := by
  intro f g h
  apply DFunLike.coe_injective
  apply (ha.prodMap ha).equalizer f.continuous g.continuous
  exact h

theorem measurable_reconstruction {S : Type*} [MetricSpace S] [CompactSpace S]
    [SecondCountableTopology S] (a : ℕ → S) (ha : DenseRange a) :
    MeasurableSet (range (distanceEntries a)) ∧
    ∃ R : (ℕ × ℕ → ℝ) → C(S × S, ℝ), Measurable R ∧
      (∀ d : C(S × S, ℝ), R (distanceEntries a d) = d) ∧
      (∀ c ∉ range (distanceEntries a), R c = 0) := by
  have hc : Continuous (distanceEntries a) := continuous_pi fun _ => continuous_eval_const _
  have he := hc.measurableEmbedding (distanceEntries_injective a ha)
  refine ⟨he.measurableSet_range, Function.extend (distanceEntries a) id (fun _ => 0),
    he.measurable_extend measurable_id measurable_const, ?_, ?_⟩
  · intro d
    exact he.injective.extend_apply _ _ d
  · intro c hc
    exact Function.extend_apply' _ _ _ hc

/-- Independence of every auxiliary chart follows from these original entries. -/
theorem extension_unique {S : Type*} [TopologicalSpace S]
    (a : ℕ → S) (ha : DenseRange a) (d e : C(S × S, ℝ))
    (h : ∀ i j, d (a i, a j) = e (a i, a j)) : d = e :=
  distanceEntries_injective a ha (funext fun ij => h ij.1 ij.2)

end CriticalFK.P03
