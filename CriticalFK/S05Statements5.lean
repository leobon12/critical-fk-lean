import CriticalFK.S05Statements4
import CriticalFK.S05DefsTopology
import CriticalFK.S05DefsLists

/-! Explicit construction obligations required by the total definitions.
These do not supply hypotheses to any numbered proposition. They give
provers separate targets for the otherwise implicit existence/measurability
steps, and keep defaults from silently being accepted as the actual objects. -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.S05

/-- J1/evaluation agreement, pp.40–43. Finite horizon Borel sigma-algebras
are exactly those of the stopped coordinate paths. from: càdlàg path theory. -/
def J1SigmaAgreement : Prop :=
  ∀ M : ℝ≥0, @borel LengthPath (j1Topology M) = prefixSigma M

/-- Kernel measurability and positive masses, pp.39–43. The actual imported
S04 kernels, not arbitrary assumed probability kernels, have these properties.
from: S04.L4_4, S04 marking/label construction. -/
def DiskKernelRegularity : Prop :=
  ∀ γ : ℝ, Subcritical γ ∨ γ = 2 →
    Measurable (K γ) ∧ Measurable (J γ) ∧
    (∀ l > 0, IsProbabilityMeasure (K γ l)) ∧
    ∀ z ∈ positiveSplits, IsProbabilityMeasure (J γ z) ∧
      AEMeasurable (auxiliaryClosedState γ)
        (S04.auxiliaryMarkLaw γ (total z) (z.1 / total z))

/-- Lévy–Itô construction, p.40. Dyadic compensated sums converge uniformly
on compact time intervals almost surely. The selected càdlàg version is
therefore the actual jump process, not its fallback.
from: marked Poisson construction and square-integrable small-jump bounds. -/
def StableConstruction : Prop :=
  ∀ γ : ℝ, Subcritical γ →
    AEMeasurable (stablePair γ) ((stableJumpsLaw γ).prod (stableJumpsLaw γ)) ∧
    ∀ᵐ j ∂(stableJumpsLaw γ).prod (stableJumpsLaw γ),
      IsCadlag (fun t => (stableCoordinate γ j.1 t, stableCoordinate γ j.2 t)) ∧
      ∀ M : ℝ≥0, ∀ ε > 0, ∀ᶠ n in atTop, ∀ t ∈ Icc 0 M,
        dist (compensatedSum γ j.1 ((1 / 2 : ℝ) ^ n) t,
              compensatedSum γ j.2 ((1 / 2 : ℝ) ^ n) t)
          ((stablePair γ j).val t) < ε

/-- The lengths are the start plus the compensated sums of the recorded cuts: raw
dyadic limits, read only BEFORE the lifetime. -/
def LengthsFromCuts (γ : ℝ) (z : Split) (e : E) : Prop :=
  ∀ t, Survives e t → e.lengths.val t = z +
    (stableCoordinate γ (recordJumps e false) t, stableCoordinate γ (recordJumps e true) t)

/-- Probability and path regularity of the quantum-clock readout. The almost sure
clauses concern `remaining` at all times, so they are said on the sample space.
For almost every split, as U4_4_stable, U4_4_clock and p.43. This is
separate from the unclocked geometric exploration input to avoid a dependency
cycle with count recovery. from: U4_4_halfplane, U4_4_stable, U4_4_clock,
S04.L4_5 and the deterministic component construction. -/
def ExplorationRegularity : Prop :=
  ∀ γ : ℝ, Subcritical γ → ∀ᵐ z ∂volume.restrict positiveSplits,
      AEMeasurable (fun p : MarkedD × Geometry => pinchRun γ p.1 p.2)
        ((J γ z).prod (branchLaw (kappa γ))) ∧
      IsProbabilityMeasure (pinchExplorationLaw γ z) ∧
      ∀ᵐ p ∂(J γ z).prod (branchLaw (kappa γ)),
        let e : E := pinchRun γ p.1 p.2
        e.lengths.val 0 = z ∧ 0 < e.lifetime ∧
        LocallyFinite e.offspring ∧ LengthsFromCuts γ z e ∧
        (∀ t, Survives e t → e.lengths.val t ∈ positiveSplits) ∧
        (∀ t, Survives e t → ∃ c, e.remaining t = some c) ∧
        (∀ t, ¬ Survives e t → e.remaining t = none ∧ e.lengths.val t = 0) ∧
        (∀ t i, Survives e t → sideValue (jump e.lengths t) i ≠ 0 →
          ∃! c, (∃ n, e.offspring n = some c) ∧ c.time = t ∧ c.side = i) ∧
        ∀ n c, e.offspring n = some c →
          c.perimeter = |sideValue (jump e.lengths c.time) c.side| ∧
          (c.positive = true ↔ 0 < sideValue (jump e.lengths c.time) c.side) ∧
          c.root = e.geometry.trunk c.time

/-- Actual readout, pp.39–43. Selected charts are genuine conformal charts;
fields are the charge-transformed parent fields, source is the Loewner tip
access, and the target is its original access. No assertion is made about
arbitrary values of a chart outside the closed disk. For almost every split, p.43.
from: U4_4_exploration, U4_4_clock, S04.L4_5, U4_5_closure,
PinchAccessSpecification. -/
def ExplorationReadout : Prop :=
  ∀ γ : ℝ, Subcritical γ → ∀ᵐ z ∂volume.restrict positiveSplits,
  ∀ᵐ p ∂(J γ z).prod (branchLaw (kappa γ)),
    let e := pinchRun γ p.1 p.2
    (∀ t c, e.remaining t = some c →
      IsComponentChart (targetComponent p.1 p.2 (completeAt γ p.1 p.2 t)) c.chart ∧
      c.disk.1 = pulledDisk γ p.1.1.1 c.chart ∧
      c.source = tipPrime p.1 p.2 (completeAt γ p.1 p.2 t) c.chart ∧
      c.source = c.disk.2 ∧ c.chart c.target = p.1.2 ∧
      c.chart c.source = e.geometry.trunk t ∧
      c.source ∈ S04.boundaryCircle ∧ c.target ∈ S04.boundaryCircle ∧
      c.source ≠ c.target ∧ ∀ i q, c.prime i q = sidePrime c i q) ∧
    ∀ n c, e.offspring n = some c →
      0 < c.time ∧ Survives e c.time ∧ 0 < c.perimeter ∧
      c.disk.1 = pulledDisk γ p.1.1.1 c.chart ∧
      c.root = c.chart c.disk.2 ∧ c.disk.2 ∈ S04.boundaryCircle ∧
      (∀ q, c.prime q = S04.boundaryLabel c.disk.1.2.2 c.disk.2
        ((if c.side != c.positive then q else -q) / c.perimeter))

/-- Incoming regular seam points determine the actual pinch prime end, pp.39–47,
including non-Jordan parent boundaries. The selector's convergence, nonempty
approach filter and landing are conclusions. from: U4_5_access,
U4_5_closure, U4_4_exploration. -/
def PinchAccessSpecification : Prop :=
  ∀ γ : ℝ, Subcritical γ → ∀ z ∈ positiveSplits,
  ∀ᵐ p ∂(J γ z).prod (branchLaw (kappa γ)),
    ∀ n c, rawCut γ p.1 p.2 n = some c →
      (𝓝[incomingTimes p.1 p.2 c] c.time).NeBot ∧
      Tendsto (fun s => primePreimage c.chart (parentTrace p.1 p.2 s))
        (𝓝[incomingTimes p.1 p.2 c] c.time) (𝓝 (incomingPrime p.1 p.2 c)) ∧
      incomingPrime p.1 p.2 c ∈ S04.boundaryCircle ∧
      c.chart (incomingPrime p.1 p.2 c) = c.root

/-- Tail-map existence and field-past measurability, pp.40–42. These are
separate from the asymptotic estimates. from: U4_4_exploration, U4_4_clock. -/
def TailReadout : Prop :=
  ∀ γ : ℝ, Subcritical γ → ∀ t : ℝ≥0,
    AEMeasurable (stripOutput γ t) ((sigmaD γ).prod (branchLaw (kappa γ))) ∧
    ∀ᵐ p ∂(sigmaD γ).prod (branchLaw (kappa γ)),
      Survives (run γ (fieldParent (liftField p.1)) p.2) t →
        TailChart (targetComponent (fieldParent (liftField p.1)) p.2
          (completeAt γ (fieldParent (liftField p.1)) p.2 t))
          (tailChart γ (liftField p.1) p.2 t) ∧
        TipEnd (fieldParent (liftField p.1)) p.2
          (completeAt γ (fieldParent (liftField p.1)) p.2 t)
          (tailChart γ (liftField p.1) p.2 t)

/-- Finite chronological lists are measurable from the observed length
past. This supplies the explicit selections used to exhaust all offspring.
from: càdlàg jump finiteness and J1SigmaAgreement. -/
def ThresholdListRegularity : Prop :=
  ∀ M : ℝ≥0, ∀ ε : ℝ, 0 < ε →
    (∀ z : LengthPath, (jumpWindow z M ε).Finite) ∧
    Measurable[prefixSigma M] (fun z => thresholdList z M ε) ∧
    ∀ z : LengthPath,
      (thresholdList z M ε).Nodup ∧
      ∀ p, p ∈ thresholdList z M ε ↔ p ∈ jumpWindow z M ε

/-- Smooth test-kernel regularity; smooth means ℕ∞, not analytic.
from: elementary compactly supported bump calculus. -/
def TailKernelRegularity : Prop :=
  ∀ v : ℝ, 0 < v → ContDiff ℝ (⊤ : ℕ∞) (tailKernel v) ∧
    HasCompactSupport (tailKernel v)

end CriticalFK.S05
