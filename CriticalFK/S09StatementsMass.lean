import CriticalFK.S09DefsMass
import CriticalFK.S09StatementsJoint

noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.S09

/-- Equal finite laws plus domination force equality, even with infinite
first moments. This is the safe argument for the inverse-exponential areas.
from: LQGMetric.LM.t17v_ae_eq_of_le_of_map_eq (audited in R09). -/
def EqualLawDomination : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (Q : Measure Ω) [IsFiniteMeasure Q]
    (U V : Ω → ℝ), Measurable U → Measurable V →
    (∀ᵐ ω ∂Q, U ω ≤ V ω) → Q.map U = Q.map V → ∀ᵐ ω ∂Q, U ω = V ω

/-- U5.17a, p.82: general deeper-generation identification. The hypotheses
test paths only STRICTLY ABOVE the fresh generation. They never make a cell
mass independent of its own future exploration. The conclusion is the full
JOINT path/mass law, not a collection of one-dimensional marginals.
from: L3_5, E3_7, L3_2, P5_3, L5_8, L5_10, L5_11, EqualLawDomination. -/
def U5_17a : Prop :=
  ∀ (P : Type) [TopologicalSpace P] [PolishSpace P] [MeasurableSpace P] [BorelSpace P]
    (μ : ℕ → Measure (MassArray P)) (ν : Measure (MassArray P)),
    (∀ n, IsProbabilityMeasure (μ n)) → IsProbabilityMeasure ν →
    (∀ n, ∀ᵐ x ∂μ n, DominatesChildren x) →
    (∀ᵐ x ∂ν, ConservesChildren x) →
    (∀ d, FiniteWeakly (fun n => (μ n).map (generationView d)) (ν.map (generationView d))) →
    (∀ a, FiniteWeakly (fun n => (μ n).map (fun x => x.2 a))
      (ν.map (fun x => x.2 a))) →
    FiniteWeakly μ ν ∧
    ∀ ξ : Measure (MassArray P), FiniteWeakly μ ξ →
      ξ = ν ∧ ∀ᵐ x ∂ξ, ConservesChildren x

/-- Deterministic finite-measure spatial transfer, p.82. Entire matched
cells, total mass, and omitted mass are controlled. It deliberately does
not normalize the unconditioned flag measure to probability (repair C2).
from: U5_17a, P5_16, L5_8, E3_7. -/
def WeakAreaTransfer : Prop :=
  ∀ (Y : Type) [MetricSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (μ : ℕ → Measure Y) (ν : Measure Y),
    (∀ n, IsFiniteMeasure (μ n)) → IsFiniteMeasure ν →
    Tendsto (fun n => (μ n univ).toReal) atTop (𝓝 ((ν univ).toReal)) →
    ∀ (C : ℕ → Set Y) (A : ℕ → ℕ → Set Y),
    (∀ n i, MeasurableSet (A n i)) →
    (∀ ε > 0, ∀ η > 0, ∃ J : Finset ℕ, SmallMassPartition ν C J ε η ∧
      (∀ n, Set.PairwiseDisjoint (J : Set ℕ) (A n)) ∧
      (∀ i ∈ J, Tendsto (fun n => (μ n (A n i)).toReal) atTop
        (𝓝 ((ν (C i)).toReal))) ∧
      (∀ δ > 0, ∀ᶠ n in atTop, ∀ i ∈ J, ∀ x ∈ A n i,
        ∃ y ∈ C i, dist x y < δ)) →
    FiniteWeakly μ ν

/-- P5.17, p.82, general form usable for any compatible area-additive routing:
the joint array identification and the finite-measure spatial transfer.
In the paper μ_n gives each flag 1/(4n), so each Tutte triangle has 1/(2n);
the ring contribution is included in total mass and disappears in the leftover.
from: U5_17a, WeakAreaTransfer, JointAreaConvergence, P5_16, L5_8, E3_7. -/
def P5_17 : Prop := U5_17a ∧ WeakAreaTransfer ∧ JointAreaConvergence

end CriticalFK.S09
