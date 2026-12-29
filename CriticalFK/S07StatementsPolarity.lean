import CriticalFK.S07DefsTopology

noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.S07

/-- L5.5a, p.58: no two real trunk times link; no simultaneous side records;
jump pre-values cannot link backward and post-values cannot link forward.
At each fixed positive time there is no nontrivial record. The probability-one
event in the first clause is simultaneous in the random jump times.
from: L5_1, D5_2, X-Levy, X-TaylorWendel (borderline 1/2-range polarity). -/
def L5_5a : Prop := ∀ z ∈ F04.positiveQuadrant,
  (∀ᵐ v ∂cornerLaw z, Polarity v ∧
    (∀ j, IsJump v j →
      (∀ u w : Occurrence v, u.val.1 = j.2 →
        u.val.2 = contourBefore v j.2 j.1 → w.val.2 < u.val.2 → ¬ DirectLink v u w) ∧
      (∀ u w : Occurrence v, u.val.1 = j.2 →
        u.val.2 = contourAfter v j.2 j.1 → u.val.2 < w.val.2 → ¬ DirectLink v u w) ∧
      (∀ a, a ≠ j.2 → ¬ NontrivialIncident v a j.1))) ∧
  (∀ t : ℝ≥0, 0 < t → ∀ᵐ v ∂cornerLaw z,
    (t : ℝ≥0∞) < v.1 → ∀ a, ¬ NontrivialIncident v a t) ∧
  (∀ᵐ v ∂cornerLaw z,
    volume {t : ℝ | 0 < t ∧ ENNReal.ofReal t < v.1 ∧
      ∃ a, NontrivialIncident v a (Real.toNNReal t)} = 0)

/-- L5.5b, pp.57–59: construct the prime-side hull decomposition; it is closed,
its classes are proper connected nonseparating compacta meeting the skeleton,
and its filled quotient is a sphere. This is deterministic and stays general.
from: D5_2, L5_5a, X-Moore; prime-end access and finite gluing-chain lemmas. -/
def L5_5b : Prop := ∀ v, CornerRegular v → Polarity v →
  ∃ A : AuxiliaryModel v, TangentConfiguration v A ∧ PrimeSideModel v A ∧
    MooreDecomposition v A ∧ Nonempty (AuxiliaryQuotient v A ≃ₜ AuxiliarySphere) ∧
    Set.InjOn (auxiliaryProjection v A ∘ OnePoint.some)
      (Metric.sphere (0 : ℂ) 1) ∧
    Set.InjOn (auxiliaryProjection v A ∘ OnePoint.some ∘ diameterPoint v)
      (Icc 0 v.1.toNNReal) ∧
    ∀ n, Set.InjOn (auxiliaryProjection v A ∘ OnePoint.some)
      (frontier (tangentDisk v A n))

/-- General deterministic degree/closed-fiber lemma used by L5.5d. The dense
regular set has SINGLETON GLOBAL fibers; local injectivity would not suffice.
from: degree of sphere maps, X-Engelking countable closed-sum theorem. -/
def SphereMap_homeomorphism : Prop :=
  ∀ (F : C(AuxiliarySphere, AuxiliarySphere)) R C,
    RegularFiberData F R C → ∃ e : AuxiliarySphere ≃ₜ AuxiliarySphere,
      ∀ x, e x = F x

end CriticalFK.S07
