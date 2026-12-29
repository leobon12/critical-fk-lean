import CriticalFK.S11StatementsLengths

/-! P229: exact replacement for the third clause of `S11.LocalLengthReadouts`. The old text asks that ALL jumps whose component lies in U have
the same sizes in both branches. A component which is closed off by the part of the path
before the segment is not determined by the segment. -/
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P229
open S11

/-- Off the designated finite sets F, G every jump of B on (a,b] has a partner among the
jumps of C on (c,e]: at the same point of the common trunk segment, on the same side, of the
same sign, cutting off the same physical component, whose closure is in U. -/
def SharedJumps (B C : S07.CriticalBranch) (f g : ℂ → Sph) (a b c e : ℝ≥0) (U : Window)
    (F G : Finset (ℝ≥0 × S07.Side)) : Prop :=
  ∀ t side ch, t ∈ Ioc a b → S07.jumpComponent B t side = some ch → (t, side) ∉ F →
    closure (f '' (ch.chart '' IGBlueprint.D)) ⊆ onSphere U ∧
    ∃ t' ∈ Ioc c e, (t', side) ∉ G ∧ ∃ dh, S07.jumpComponent C t' side = some dh ∧
      f (B.exploration.geometry.trunk t) = g (C.exploration.geometry.trunk t') ∧
      ch.positive = dh.positive ∧
      f '' (ch.chart '' IGBlueprint.D) = g '' (dh.chart '' IGBlueprint.D)

/-- The swept increments and the elapsed clocks agree off ANY designated finite sets which
contain all jumps without a partner; a common whole frontier gives the absolute path. -/
def SegmentReadouts (d : DepthReader) (w : ComparisonSample) (U : Window) : Prop :=
  ∀ s n j r m k a b c e, MatchedInternalSegments w d s n j r m k a b c e U →
    let B := fullBranch d w s n ((w.2 s n).2 j)
    let C := fullBranch d w r m ((w.2 r m).2 k)
    let f := (w.1.quantum s n).embed
    let g := (w.1.quantum r m).embed
    ∀ F G : Finset (ℝ≥0 × S07.Side),
      SharedJumps B C f g a b c e U F G → SharedJumps C B g f c e a b U G F →
      (∀ side, localIncrement (S07.branchPath B) side a b F =
        localIncrement (S07.branchPath C) side c e G) ∧
      elapsedClock (S07.branchPath B) a b F = elapsedClock (S07.branchPath C) c e G ∧
      (SameFrontier B C f g a c U → F = ∅ → G = ∅ → ∀ δ : ℝ≥0, δ ≤ b - a →
        B.exploration.lengths.val (a + δ) = C.exploration.lengths.val (c + δ))

def LocalLengthReadouts (d : DepthReader) (w : ComparisonSample) (U : Window) : Prop :=
  (∀ s n r m V arc, Present d w.1 s n → Present d w.1 r m → V ≤ U →
    MeasurableSet arc → SameSideArc (slotCaller d w.1 s n).node.domain
      (slotCaller d w.1 r m).node.domain V arc →
    (localBoundaryMeasure w s n V).restrict arc =
      (localBoundaryMeasure w r m V).restrict arc) ∧
  (∀ s n j, Present d w.1 s n →
    FrontierCoverage (S07.branchPath (fullBranch d w s n ((w.2 s n).2 j)))) ∧
  SegmentReadouts d w U

/-- The geometric half, which belongs to U6.birthAttachments (p. 108, "complementary-domain
identifications ... have only finitely many crossing groupings"): finite F, G exist, and
none is needed when the whole remaining frontiers agree. -/
def SegmentGroupings (d : DepthReader) (w : ComparisonSample) (U : Window) : Prop :=
  ∀ s n j r m k a b c e, MatchedInternalSegments w d s n j r m k a b c e U →
    let B := fullBranch d w s n ((w.2 s n).2 j)
    let C := fullBranch d w r m ((w.2 r m).2 k)
    let f := (w.1.quantum s n).embed
    let g := (w.1.quantum r m).embed
    ∃ F G : Finset (ℝ≥0 × S07.Side),
      SharedJumps B C f g a b c e U F G ∧ SharedJumps C B g f c e a b U G F ∧
      (SameFrontier B C f g a c U → F = ∅ ∧ G = ∅)

end CriticalFK.P229
