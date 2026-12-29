import CriticalFK.S11DefsScaling
import CriticalFK.P229Repairs

/-! P230: exact replacement for the second clause of `S11.WeylReadouts`. -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P230
open S11

/-- Same-side boundary measures scale. (Clause 1 of `S11.WeylReadouts`, unchanged.) -/
def WeylBoundary (d : DepthReader) (w : ComparisonSample) (U : Window) (a : ℕ → ℝ) : Prop :=
  ∀ s n r m V arc, Present d w.1 s n → Present d w.1 r m → V ≤ U →
    MeasurableSet arc → SameSideArc (slotCaller d w.1 s n).node.domain
      (slotCaller d w.1 r m).node.domain V arc →
    (localBoundaryMeasure w s n V).restrict arc =
      ENNReal.ofReal (Real.exp (a s - a r)) • (localBoundaryMeasure w r m V).restrict arc

/-- Increments and elapsed times scale off ANY designated finite sets which contain all jumps
without a partner; a common whole frontier gives the absolute scaled path. -/
def WeylSegments (d : DepthReader) (w : ComparisonSample) (U : Window) (a : ℕ → ℝ) : Prop :=
  ∀ s n j r m k t u v z, MatchedInternalSegments w d s n j r m k t u v z U →
    let B := fullBranch d w s n ((w.2 s n).2 j)
    let C := fullBranch d w r m ((w.2 r m).2 k)
    let f := (w.1.quantum s n).embed
    let g := (w.1.quantum r m).embed
    let scale := Real.exp (a s - a r)
    ∀ F G : Finset (ℝ≥0 × S07.Side),
      P229.SharedJumps B C f g t u v z U F G → P229.SharedJumps C B g f v z t u U G F →
      (∀ side, localIncrement (S07.branchPath B) side t u F =
        scale * localIncrement (S07.branchPath C) side v z G) ∧
      elapsedClock (S07.branchPath B) t u F = scale * elapsedClock (S07.branchPath C) v z G ∧
      (SameFrontier B C f g t v U → F = ∅ → G = ∅ → ∀ δ : ℝ≥0, δ ≤ z - v →
        B.exploration.lengths.val (t + ⟨scale, (Real.exp_pos _).le⟩ * δ) =
          scale • C.exploration.lengths.val (v + δ))

def WeylReadouts (d : DepthReader) (w : ComparisonSample) (U : Window) (a : ℕ → ℝ) : Prop :=
  WeylBoundary d w U a ∧ WeylSegments d w U a

/-- U6.weylLength-local with the repaired readout. -/
def U6_weylLength_local : Prop :=
  ∀ d : DepthReader, IsGraphDepth d → ∀ K U p q a P,
    ShiftedComparisonLaw d K U p q a P →
  ∀ Q : Measure ComparisonSample, IsProbabilityMeasure Q → FreshEndpointCoupling P Q →
    ∀ᵐ w ∂Q, WeylReadouts d w U a

/-- U6.weylLength with the repaired local clause. -/
def U6_weylLength : Prop :=
  S11.U6_weylLength_boundary ∧ S11.U6_weylLength_clock ∧ S11.U6_weylLength_path ∧
    U6_weylLength_local

/-- U6.lengthReadout-comparison with P229's repaired readouts. -/
def U6_lengthReadout_comparison : Prop :=
  ∀ d : DepthReader, IsGraphDepth d → ∀ K U p q P, ComparisonLaw d K U p q P →
  ∀ Q : Measure ComparisonSample, IsProbabilityMeasure Q → FreshEndpointCoupling P Q →
    ∀ᵐ w ∂Q, P229.LocalLengthReadouts d w U

end CriticalFK.P230
