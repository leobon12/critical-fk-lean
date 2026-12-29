import CriticalFK.S11StatementsLengths
import CriticalFK.P231TreeSame

/-! P231: C6.15-future over the exploration at the critical value of `S44`. The texts are those of `S11DefsExperiment` (`fullBranch`),
`S11DefsEnrichment` (`callerFuture`, `SharedInternalFutures`, `CanonicalInternalFutures`; `launchStates` is `jumpStates`) and
`S11StatementsLengths` (`C6_15_future`), with `S44.branchInField`, `S44.initialLaunch`, `S44.childLaunch` for the `S07` names.
After the switch of `S07` to `S44` these are the statements of `S11` themselves. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P231
open S11

def critBranch (d : DepthReader) (w : ComparisonSample) (s n : ℕ) (y : ℂ) : S07.CriticalBranch :=
  S44.branchInField (((w.1.quantum s n).disk, (w.2 s n).1), y)
    ((slotCaller d w.1 s n).node.mean * S10.heightGap) (unitScalar d w.1 s n)

def critFuture (d : DepthReader) (w : ComparisonSample) (s n : ℕ)
    (u : S07.Node → ℝ) : S07.Node → Option UnchartedLaunch :=
  fun v => (launchStates ((w.1.quantum s n).disk, (w.2 s n).1)
    ((slotCaller d w.1 s n).node.mean * S10.heightGap) (unitScalar d w.1 s n) u v).map
      (unchartedLaunch (w.1.quantum s n).embed)

def CritSharedFutures (d : DepthReader) (w : ComparisonSample)
    (U : Window) (u : S07.Node → ℝ) : Prop :=
  ∀ s n r m, Present d w.1 s n → Present d w.1 r m →
    InternalCaller (slotCaller d w.1 s n) (points U) →
    SameCaller (slotCaller d w.1 s n) (slotCaller d w.1 r m) →
    sourcePoint w s n = sourcePoint w r m →
      critFuture d w s n u = critFuture d w r m u

def CritCanonicalFutures (d : DepthReader) (w : ComparisonSample) (U : Window) : Prop :=
  ∀ s n r m, Present d w.1 s n → Present d w.1 r m →
    InternalCaller (slotCaller d w.1 s n) (points U) →
    SameCaller (slotCaller d w.1 s n) (slotCaller d w.1 r m) →
    ∀ i, Present d w.1 s i →
      points (slotCaller d w.1 s i).node.domain ⊆ points (slotCaller d w.1 s n).node.domain →
      (Descends (slotCaller d w.1 s n) (slotCaller d w.1 s i) ∨
        closure (onSphere (slotCaller d w.1 s i).root.domain) ⊆ onSphere U) →
      ∃ k, Present d w.1 r k ∧
        SameCaller (slotCaller d w.1 s i) (slotCaller d w.1 r k) ∧
        sourcePoint w s i = sourcePoint w r k ∧
        range (targetPoint w s i) = range (targetPoint w r k) ∧
        ∀ j l, targetPoint w s i j = targetPoint w r k l →
          SameFullBranch (critBranch d w s i ((w.2 s i).2 j))
            (critBranch d w r k ((w.2 r k).2 l))
            (w.1.quantum s i).embed (w.1.quantum r k).embed

/-- **C6.15-future over S44.** -/
def CritFuture : Prop :=
  ∀ d : DepthReader, IsGraphDepth d → ∀ K U p q P, ComparisonLaw d K U p q P →
  ∀ Q : Measure ComparisonSample, IsProbabilityMeasure Q → FreshEndpointCoupling P Q →
    ∀ᵐ w ∂Q, ∀ V, LocallyCoupledEndpoints d w K V U →
      CritCanonicalFutures d w U ∧
      ∀ᵐ u ∂S07.freshTreeUniforms, CritSharedFutures d w U u

end CriticalFK.P231
