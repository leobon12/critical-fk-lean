import CriticalFK.S11DefsBirths
import CriticalFK.S11DefsExperiment
import CriticalFK.S11DefsScaling

noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.S11

/-- U6.clockReadout, p. 108. ALL positive discoveries recover Cauchy time,
uniformly over both endpoints of every compact surviving segment. One side
uses 2ε; both sides use ε. Any finite set of crossing jumps may be removed.
Repair: transfer the raw beta=1 Poisson strong law by local absolute
continuity; do not call the conditioned jumps Poisson.
from: L5.1, P5.3, U6.birthAttachments, U6.lengthReadout; X-PoissonClock. -/
def U6_clockReadout : Prop :=
  ∀ z ∈ F04.positiveQuadrant, ∀ᵐ v ∂S07.cornerLaw z,
    (∀ T : ℝ≥0, (T : ℝ≥0∞) < v.1 → UniformClock v T) ∧
    ∀ (F : Finset (ℝ≥0 × S07.Side)) (s t : ℝ≥0), s ≤ t → (t : ℝ≥0∞) < v.1 →
      elapsedClock v s t F = (t : ℝ) - s

/-- U6.weylLength-boundary, pp. 107–108. A constant a added to the critical
Liouville field multiplies SAME-SIDE boundary length by exp(a), and leaves
normalized endpoint sampling unchanged. from: L4.5, U6.sourcePools;
X-BoundaryGMC. The scalar GFF J is not shifted. -/
def U6_weylLength_boundary : Prop :=
  (∀ s : ℝ, 0 < s → ∀ a : ℝ, ∀ᵐ d ∂S04.criticalDisk s,
    S04.stripLength 2 (shift d.1 a) = ENNReal.ofReal (Real.exp a) • S04.stripLength 2 d.1) ∧
  ∀ (E : Type) [MeasurableSpace E] (ν : Measure E) (a : ℝ),
    0 < ν univ → ν univ < ⊤ →
    lengthSampling (ENNReal.ofReal (Real.exp a) • ν) = lengthSampling ν

/-- U6.weylLength-clock, p. 108. Rescaling a complete Cauchy length path
by b>0 changes its clock by b, including arbitrary selected segment ends.
The pointwise rescaling is the comparison being made, not an assumed clock
theorem. from: U6.clockReadout. -/
def U6_weylLength_clock : Prop :=
  ∀ z ∈ F04.positiveQuadrant, ∀ b : ℝ≥0, 0 < b → ∀ᵐ v ∂S07.cornerLaw z,
    ∀ w : S07.CornerPath,
      w.1 = (b : ℝ≥0∞) * v.1 →
      (∀ t : ℝ≥0, w.2.val t = (b : ℝ) • v.2.val (t / b)) →
      ∀ s t : ℝ≥0, s ≤ t → (t : ℝ≥0∞) < v.1 →
        elapsedClock w (b * s) (b * t) ∅ = (b : ℝ) * elapsedClock v s t ∅

/-- U6.weylLength-path, pp. 107–108. Actual critical signed branches use
the same source/target occurrences and unparametrized geometry. In their new
time the entire length path is Z'(u)=exp(a) Z(u/exp(a)), also at jumps.
from: L4.5, P5.3, P5.7, U6.lengthReadout, U6.clockReadout. -/
def U6_weylLength_path : Prop :=
  ∀ z ∈ F04.positiveQuadrant, ∀ c a : ℝ, ∀ᵐ w ∂S07.signedInputLaw z c,
    let d := w.1
    let scaled : S05.MarkedD :=
      ((S04.diskState 2 (shift d.1.1.1 a), d.1.2), d.2)
    let before := S07.branchInField d c w.2
    let after := S07.branchInField scaled c w.2
    let b : ℝ≥0 := ⟨Real.exp a, (Real.exp_pos a).le⟩
    after.exploration.lifetime = (b : ℝ≥0∞) * before.exploration.lifetime ∧
    ∀ t : ℝ≥0, (t : ℝ≥0∞) < before.exploration.lifetime →
      after.exploration.lengths.val (b * t) = (b : ℝ) • before.exploration.lengths.val t ∧
      after.exploration.geometry.trunk (b * t) = before.exploration.geometry.trunk t

/-- U6.weylLength-local, pp. 107–108. Agreement up to constants is required
only in the agreement window and measured collars. Local increments and
elapsed times scale, while a complete matching frontier supplies the
absolute scaled path. from: L4.5, U6.lengthReadout, U6.clockReadout. -/
def U6_weylLength_local : Prop :=
  ∀ d : DepthReader, IsGraphDepth d → ∀ K U p q a P,
    ShiftedComparisonLaw d K U p q a P →
  ∀ Q : Measure ComparisonSample, IsProbabilityMeasure Q → FreshEndpointCoupling P Q →
    ∀ᵐ w ∂Q, WeylReadouts d w U a

/-- U6.weylLength, pp. 107–108. Boundary measures, normalized endpoint
sampling, path geometry, length paths and elapsed clock have their precise
constant-shift transformation. No metric or area scaling is substituted.
from: L4.5, U6.sourcePools, U6.lengthReadout, U6.clockReadout. -/
def U6_weylLength : Prop :=
  U6_weylLength_boundary ∧ U6_weylLength_clock ∧ U6_weylLength_path ∧ U6_weylLength_local

end CriticalFK.S11
