import CriticalFK.S07DefsCanonical
import CriticalFK.S05DefsGeometry
import CriticalFK.S05DefsStrip
import CriticalFK.S05DefsCLECoupling

/-! Good subcritical splits (L4.7, p. 43; L5.4, p. 53). Sections 4.4-4.8 give their
conclusions for ALMOST EVERY starting split only, and L5.4-L5.6 use them at the
approximating starts. Here each conclusion is said at ONE split `z`; the texts are those of
S05, and `goodSplit_ae` (S07GlueGood) proves from the S05 statements that almost every
split is good. Predicates on deterministic (γ,z), not assumptions of an S07 theorem. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.S07
open S05 (J branchLaw kappa pinchRun pinchExplorationLaw Survives sideValue jump
  MarkedD Geometry E stableCoordinate recordJumps LocallyFinite positiveSplits
  IsComponentChart targetComponent completeAt pulledDisk tipPrime sidePrime)

/-- Length law (`U4_4_stable`) and marked factorization (`DeterministicFactorization`) at the
DYADIC times: the null set of splits depends on the time, and p. 43 uses dyadic times. -/
def DyadicLawsAt (γ : ℝ) (z : ℝ × ℝ) : Prop :=
  ∀ m k : ℕ, let t : ℝ≥0 := (k : ℝ≥0) / 2 ^ m
    ((pinchExplorationLaw γ z).restrict {e | Survives e t}).map
      (fun e => S05.stoppedPath e.lengths t) = S05.survivingStableLaw γ z t ∧
    S05.MarkedFactorization γ (pinchExplorationLaw γ z) (fun _ => t) (S05.lengthPast t)

/-- `StoppingFactorization` (L4.7) and the uniform closure limit of the later maps in the
true post-jump disk (`U4_4_postmap`), at selected stopping jumps. -/
def StoppingLawsAt (γ : ℝ) (z : ℝ × ℝ) : Prop :=
  ∀ τ : E → ℝ≥0, S05.IsCompletedLengthStop (pinchExplorationLaw γ z) τ →
  (∀ᵐ e ∂pinchExplorationLaw γ z, Survives e (τ e) → S05.SelectedJump e (τ e)) →
  S05.MarkedFactorizationOn γ ((J γ z).prod (branchLaw (kappa γ)))
    (fun p => pinchRun γ p.1 p.2) τ (S05.completedStopPast (pinchExplorationLaw γ z) τ) ∧
  ∀ᵐ p ∂(J γ z).prod (branchLaw (kappa γ)),
    let e : E := pinchRun γ p.1 p.2
    Survives e (τ e) →
    (∀ᶠ n in atTop, Survives e (S05.dyadicAbove n (τ e))) ∧
    S05.UniformClosedLimit (S05.postMap e (τ e)) id

/-- Intrinsic clock from the dyadic positive bins (`U4_4_clock`). -/
def ClockAt (γ : ℝ) (z : ℝ × ℝ) : Prop :=
  ∀ᵐ e ∂pinchExplorationLaw γ z, ∀ s t : ℝ≥0, s ≤ t → Survives e t →
    Tendsto (fun n : ℕ => S05.positiveCount e.offspring s t ((1 / 2 : ℝ) ^ n) /
      S05.countRate γ ((1 / 2 : ℝ) ^ n)) atTop (𝓝 ((t : ℝ) - s))

/-- `L4_8`: closure, protected prefixes, oriented apertures and horizontal matches. -/
def StackAt (γ : ℝ) (z : ℝ × ℝ) : Prop :=
  ∀ S : ℕ → E → ℝ≥0, S05.AdmissibleStates (pinchExplorationLaw γ z) S →
    ∀ᵐ p ∂(J γ z).prod (branchLaw (kappa γ)),
      S05.StackRule (pinchRun γ p.1 p.2) (fun n => S n (pinchRun γ p.1 p.2))

/-- `U4_5_seam`. -/
def SeamAt (γ : ℝ) (z : ℝ × ℝ) : Prop :=
  ∀ᵐ p ∂(J γ z).prod (branchLaw (kappa γ)),
    let e : E := pinchRun γ p.1 p.2
    S05.SeamEquality e ∧
    ∀ n c, e.offspring n = some c → c.positive = true → Survives e c.time →
      (∀ p, c.boundary {p} = 0) ∧
      ∀ b, e.remaining c.time = some b → ∀ p, b.boundary {p} = 0

/-- `ExplorationRegularity`. -/
def RegularAt (γ : ℝ) (z : ℝ × ℝ) : Prop :=
      AEMeasurable (fun p : MarkedD × Geometry => pinchRun γ p.1 p.2)
        ((J γ z).prod (branchLaw (kappa γ))) ∧
      IsProbabilityMeasure (pinchExplorationLaw γ z) ∧
      ∀ᵐ p ∂(J γ z).prod (branchLaw (kappa γ)),
        let e : E := pinchRun γ p.1 p.2
        e.lengths.val 0 = z ∧ 0 < e.lifetime ∧
        LocallyFinite e.offspring ∧ (∀ t, Survives e t → e.lengths.val t = z +
          (stableCoordinate γ (recordJumps e false) t, stableCoordinate γ (recordJumps e true) t)) ∧
        (∀ t, Survives e t → e.lengths.val t ∈ positiveSplits) ∧
        (∀ t, Survives e t → ∃ c, e.remaining t = some c) ∧
        (∀ t, ¬ Survives e t → e.remaining t = none ∧ e.lengths.val t = 0) ∧
        (∀ t i, Survives e t → sideValue (jump e.lengths t) i ≠ 0 →
          ∃! c, (∃ n, e.offspring n = some c) ∧ c.time = t ∧ c.side = i) ∧
        ∀ n c, e.offspring n = some c →
          c.perimeter = |sideValue (jump e.lengths c.time) c.side| ∧
          (c.positive = true ↔ 0 < sideValue (jump e.lengths c.time) c.side) ∧
          c.root = e.geometry.trunk c.time

/-- `ExplorationReadout`. -/
def ReadoutAt (γ : ℝ) (z : ℝ × ℝ) : Prop :=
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

/-- `CLEMarginalCompatibility`: the branch may be read from the CLE coupling. -/
def CLEMarginalAt (γ : ℝ) (z : ℝ × ℝ) : Prop :=
  AEMeasurable (fun p : MarkedD × S05.CLEBranch => pinchRun γ p.1 p.2.1)
    (S05.decoratedBranchExperiment γ z) ∧
  S05.decoratedExplorationLaw γ z = pinchExplorationLaw γ z

/-- Good subcritical starting splits. -/
def GoodSplit (γ : ℝ) (z : ℝ × ℝ) : Prop :=
  S05.Subcritical γ ∧ z ∈ F04.positiveQuadrant ∧
  DyadicLawsAt γ z ∧ StoppingLawsAt γ z ∧ ClockAt γ z ∧ StackAt γ z ∧ SeamAt γ z ∧
  RegularAt γ z ∧ ReadoutAt γ z ∧ CLEMarginalAt γ z

example (γ : ℝ) (z : ℝ × ℝ) (h : GoodSplit γ z) : S05.Subcritical γ := h.1

end CriticalFK.S07
