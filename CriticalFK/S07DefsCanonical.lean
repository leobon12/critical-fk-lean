import CriticalFK.S44Defs
import CriticalFK.S07DefsDriver
import CriticalFK.S05DefsRunPinch

/-! Canonical critical branch, reusing S04's marked kernels and S05's actual
geometric extraction at γ=2. The charge-2 pullback, root access, orientation,
perimeters and both clocks are supplied by that extraction, not postulated
in a law predicate. Abstract law tests are invariant under marked re-embedding.

Almost-sure statements are said on the SAMPLE space `CutSample` (parent disk,
independent branch), never on the law of the records: a measurable set of records
sees charts, labels and post states at countably many places only, so no event of
full measure for the law consists of records with, say, continuous charts. The image laws serve only for identities of laws. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.S07

abbrev CriticalBranch := Branch S05.D

def parentComponent (d : S05.MarkedD) : S05.Component S05.D :=
  { disk := d.1, chart := id, source := d.1.2, target := d.2,
    boundary := d.1.1.2.2,
    prime := fun i q => S04.boundaryLabel d.1.1.2.2 d.2
      ((if i then q else -q) / (d.1.1.2.2 univ).toReal) }

/-- One sample: the marked parent disk and the independent branch. -/
abbrev CutSample := S05.MarkedD × S05.Geometry

def cutSampleLaw (γ : ℝ) (z : ℝ × ℝ) : Measure CutSample :=
  (S05.J γ z).prod (S05.branchLaw (S05.kappa γ))

def cutLaw (z : ℝ × ℝ) : Measure CutSample := (S05.J 2 z).prod S44.critLaw

/-- The parent jointly with its actual exploration, incoming root access included. -/
def cutReadout (γ : ℝ) (p : CutSample) : CriticalBranch :=
  ⟨parentComponent p.1, S05.pinchRun γ p.1 p.2⟩

/-- Retains the parent jointly with the actual exploration, unlike a marginal
law of the length process. The same independent bSLE sampling is used at 2. -/
def chartedBranchLaw (γ : ℝ) (z : ℝ × ℝ) : Measure CriticalBranch :=
  (if γ = 2 then cutLaw z else cutSampleLaw γ z).map (cutReadout γ)

def criticalBranch (z : ℝ × ℝ) : Measure CriticalBranch :=
  (cutLaw z).map (cutReadout 2)

def branchJumpPayload (b : CriticalBranch) (j : ℝ≥0 × Side)
    (f : S05.D → ℝ≥0∞) : ℝ≥0∞ := S05.jumpPayload b.exploration (j.1, toBool j.2) f

def branchJumpKernel (b : CriticalBranch) (j : ℝ≥0 × Side)
    (f : S05.D → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ d, f d ∂S05.K 2 |sideJump (branchPath b) j.2 j.1|

/-- Actual pinch-marked quantum surfaces. Selections see time/side, never the
rational interior probe used to store the physical components. `X` is the branch
read from the sample `ω`; the event `A` is any event of the whole length path. -/
def FullMarkedLaw {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : Ω → CriticalBranch) : Prop :=
  ∀ n : ℕ, ∀ pick : CornerPath → Fin n → ℝ≥0 × Side, Measurable pick →
    (∀ v, Function.Injective (pick v)) →
    ∀ f : Fin n → S05.D → ℝ≥0∞,
      (∀ i, Measurable (f i)) → (∀ i, S05.RootInvariant 2 (f i)) →
      (∀ i d, f i d ≤ 1) →
    ∀ A : Set CornerPath, MeasurableSet A → (∀ v ∈ A, ∀ i, IsJump v (pick v i)) →
    (∫⁻ ω in (fun ω => branchPath (X ω)) ⁻¹' A,
        ∏ i, branchJumpPayload (X ω) (pick (branchPath (X ω)) i) (f i) ∂μ) =
      ∫⁻ ω in (fun ω => branchPath (X ω)) ⁻¹' A,
        ∏ i, branchJumpKernel (X ω) (pick (branchPath (X ω)) i) (f i) ∂μ

/-- Past-only two-mark kernels, at deterministic times and at stopping jumps.
Integrals on the sample space: at a random time a record has no measurable post
state; the condition on the test event is almost sure. -/
def MarkedPastLaw {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : Ω → CriticalBranch) : Prop :=
  (∀ t, S05.MarkedFactorizationOn 2 μ (fun ω => (X ω).exploration)
    (fun _ => t) (S05.lengthPast t)) ∧
  ∀ τ : S05.E → ℝ≥0, S05.IsLengthStop τ →
    (∀ᵐ ω ∂μ, S05.Survives (X ω).exploration (τ (X ω).exploration) →
      S05.SelectedJump (X ω).exploration (τ (X ω).exploration)) →
    S05.MarkedFactorizationOn 2 μ (fun ω => (X ω).exploration) τ (S05.lengthStopPast τ)

/-- Measurability of the actual readout, separately from its asserted law. -/
def CriticalReadoutMeasurable (z : ℝ × ℝ) : Prop :=
  AEMeasurable (cutReadout 2) (cutLaw z) ∧
  Measurable (@branchPath S05.D) ∧
  AEMeasurable (fun p => (cutReadout 2 p).exploration.geometry.clock) (cutLaw z)

/-- The numbered critical cutting law, with both once-marked and twice-marked
abstract tests, for the branch `X` read from a sample of `μ`. -/
def CriticalMarkedCuttingLaw {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : Ω → CriticalBranch) (z : ℝ × ℝ) : Prop :=
  IsProbabilityMeasure μ ∧ μ.map (fun ω => branchPath (X ω)) = cornerLaw z ∧
    μ.map (fun ω => ((X ω).parent.disk, (X ω).parent.target)) = S05.J 2 z ∧
    FullMarkedLaw μ X ∧ MarkedPastLaw μ X

/-- The actual domains and all signed side labels agree with the length jumps.
This is a conclusion, not an assumption on `CriticalBranch`. -/
def MatchedJumps (b : CriticalBranch) : Prop :=
  (∀ n c, b.exploration.offspring n = some c →
    ∃ a, toBool a = c.side ∧ IsJump (branchPath b) (c.time, a) ∧
      c.perimeter = |sideJump (branchPath b) a c.time| ∧
      (c.positive = true ↔ 0 < sideJump (branchPath b) a c.time)) ∧
  (∀ j, IsJump (branchPath b) j → ∃! n,
    ∃ c, b.exploration.offspring n = some c ∧ c.time = j.1 ∧ c.side = toBool j.2)

/-- One-side threshold counts, normalization 2ε. An infinite set has junk
ncard=0, so the finiteness assertion accompanies the clock theorem. -/
def positiveCount (v : CornerPath) (a : Side) (ε : ℝ) (t : ℝ≥0) : ℝ :=
  ({n | ∃ j, jumpEnumeration v n = some j ∧ j.2 = a ∧ j.1 ≤ t ∧
    ε < sideJump v a j.1}.ncard : ℝ)

def IntrinsicClock (v : CornerPath) : Prop :=
  ∀ H : ℝ≥0, (H : ℝ≥0∞) < v.1 → ∀ a,
    (∀ ε > 0, {n | ∃ j, jumpEnumeration v n = some j ∧ j.2 = a ∧
      j.1 ≤ H ∧ ε < sideJump v a j.1}.Finite) ∧
    ∀ ε > 0, ∀ᶠ n in atTop, ∀ t ≤ H,
      |2 * (1 / 2 : ℝ) ^ n * positiveCount v a ((1 / 2 : ℝ) ^ n) t - t| < ε

example (d : S05.MarkedD) : (parentComponent d).target = d.2 := rfl
example (z : ℝ × ℝ) : criticalBranch z = (cutLaw z).map (cutReadout 2) := rfl
example (γ : ℝ) (p : CutSample) : (cutReadout γ p).exploration = S05.pinchRun γ p.1 p.2 := rfl

end CriticalFK.S07
