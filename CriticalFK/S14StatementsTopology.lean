import CriticalFK.S14DefsKernels
import Mathlib.Probability.Independence.Basic
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Separation.Hausdorff

/-! General steps stay general; these are propositions, not assumed theorems. -/
open Set MeasureTheory ProbabilityTheory
open scoped Function
namespace CriticalFK.S14

/-- P7.23d, p.133. A countable disjoint closed partition of a nonempty compact
connected Hausdorff space has a member equal to the whole space. In particular
this applies to the actual parametrized Jordan circle, not a touching union.
from: X-Baire; proved implementation: CriticalFK.P04.countable_closed_partition. -/
def P7_23d : Prop :=
  ∀ (X ι : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [ConnectedSpace X] [Countable ι] (F : ι → Set X),
    (∀ i, IsClosed (F i)) → Pairwise (Disjoint on F) →
    (⋃ i, F i) = univ → ∃ i, F i = univ

/-- T7.24a, p.135. An iid sequence has finite sample range a.s. iff its common
law is concentrated on finitely many points. A non-finitely-supported law has
infinite sample range a.s. There is no deterministic bound on the random range.
from: none; proved implementation: CriticalFK.P04.iid_range_dichotomy. -/
def T7_24a : Prop :=
  ∀ (Ω Y : Type) [MeasurableSpace Ω] [MeasurableSpace Y]
    [StandardBorelSpace Y] (P : Measure Ω) [IsProbabilityMeasure P]
    (ν : Measure Y) [IsProbabilityMeasure ν] (Z : ℕ → Ω → Y),
    (∀ n, Measurable (Z n)) → iIndepFun Z P → (∀ n, P.map (Z n) = ν) →
    ((∀ᵐ ω ∂P, (range (fun n => Z n ω)).Finite) ↔ FiniteSupport ν) ∧
    (¬ FiniteSupport ν → ∀ᵐ ω ∂P, (range (fun n => Z n ω)).Infinite)

end CriticalFK.S14
