import CriticalFK.S05DefsRunPinch
import CriticalFK.S05DefsBoundary
import Mathlib.Topology.MetricSpace.HausdorffDimension

noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.S05

abbrev BranchView := (ℝ≥0 → ℂ) × (ℝ≥0 → ℝ) × (ℝ≥0 → ℝ)
def branchView (g : Geometry) : BranchView := (g.full, g.driver, g.force)
def restartedView (g : Geometry) (s : ℝ≥0) : BranchView :=
  (fun t => QuantumZipper.fwdMap (fun u => g.driver u.toNNReal) s (g.full (s + t)),
   fun t => g.driver (s + t) - g.driver s,
   fun t => g.force (s + t) - g.driver s)

def geometricRightPast (t : ℝ≥0) : MeasurableSpace Geometry :=
  ⨅ s : {s : ℝ≥0 // t < s}, geometricPast s.val

def IndependentFieldRestart : Prop :=
  ∀ κ : ℝ, 8 / 3 < κ → κ < 4 →
  ∀ (F : Type) [MeasurableSpace F] (P : Measure F), IsProbabilityMeasure P →
  ∀ σ : F × Geometry → ℝ≥0,
  (∀ t, MeasurableSet[enlargedGeometricPast P κ t]
    {p | σ p ≤ t}) →
  (∀ᵐ p ∂P.prod (branchLaw κ), ZeroGap p.2 (σ p)) →
  ∀ A : Set (F × Geometry),
  (∀ t, MeasurableSet[enlargedGeometricPast P κ t]
    (A ∩ {p | σ p ≤ t})) →
  ∀ f : BranchView → ℝ≥0∞, Measurable f →
  (∫⁻ p in A, f (restartedView p.2 (σ p)) ∂P.prod (branchLaw κ)) =
    (P.prod (branchLaw κ)) A * ∫⁻ g, f (branchView g) ∂branchLaw κ

def targetCollar (U : Set ℂ) (p : ℂ) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ r ∈ Ioo (max 0 (1 - ε)) 1, (r : ℂ) * p ∈ U

def physicalPart (d : MarkedD) (g : Geometry) (s : ℝ≥0) : IGBlueprint.Curve :=
  IGBlueprint.Curve.ofFun fun u => pt (parentTrace d g ((u * s).toNNReal))

/-- Target invariance for every prescribed countable family. Equality is of
ordered curves modulo increasing time change, not merely of trace sets. -/
def CountableTargetCoupling (κ : ℝ) : Prop :=
  ∀ source : ℂ, source ∈ S04.boundaryCircle →
  ∀ targets : ℕ → ℂ, (∀ n, targets n ∈ S04.boundaryCircle ∧ targets n ≠ source) →
  ∃ P : Measure (ℕ → Geometry), IsProbabilityMeasure P ∧
    (∀ n, P.map (fun g => g n) = branchLaw κ) ∧
    ∀ᵐ g ∂P, ∀ i j s,
      let di : MarkedD := (((0, 0, 0), source), targets i)
      let dj : MarkedD := (((0, 0, 0), source), targets j)
      targetCollar (targetComponent di (g i) s) (targets j) →
      ∃ t, physicalPart di (g i) s = physicalPart dj (g j) t

def trunkCurve (g : Geometry) : IGBlueprint.Curve :=
  IGBlueprint.Curve.ofFun fun t => if t < 1 then pt (g.trunk (t / (1 - t)).toNNReal)
    else pole

def boundaryHits (g : Geometry) : Set ℝ :=
  {x | x ≠ 0 ∧ ∃ t, g.trunk t = (x : ℂ)}

def dyadicAbove (n : ℕ) (t : ℝ≥0) : ℝ≥0 :=
  ((⌈(2 : ℝ) ^ n * (t : ℝ)⌉₊ + 1 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ n

def postMap (e : E) (τ : ℝ≥0) (n : ℕ) : ℂ → ℂ :=
  match e.remaining τ, e.remaining (dyadicAbove n τ) with
  | some a, some b => relativeChart a b
  | _, _ => id

def UniformClosedLimit (f : ℕ → ℂ → ℂ) (g : ℂ → ℂ) : Prop :=
  ∀ ε > 0, ∀ᶠ n in atTop, ∀ z ∈ Metric.closedBall (0 : ℂ) 1, ‖f n z - g z‖ < ε

/-- Disk automorphism nonescape, expressed directly by three boundary
points and a compact parameter disk. -/
def ChartTight (P : Measure E) (a : ℕ → E → ℂ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ r : ℝ, r < 1 ∧ ∀ n,
    P {e | r < ‖a n e‖} < ENNReal.ofReal ε

/-- Countable-time, all-label property used by the aggregate lemma. "Almost surely"
is said on the sample space (parent disk, branch): a measurable set of records sees
charts, labels and post states at countably many places only, so no event of full
measure on the space of records consists of records with a continuous chart. -/
def AEStack (property : E → (ℕ → ℝ≥0) → Prop) : Prop :=
  ∀ γ : ℝ, Subcritical γ →
  ∀ᵐ z ∂volume.restrict positiveSplits,
    ∀ S : ℕ → E → ℝ≥0, AdmissibleStates (pinchExplorationLaw γ z) S →
      ∀ᵐ p ∂(J γ z).prod (branchLaw (kappa γ)),
        property (pinchRun γ p.1 p.2) (fun n => S n (pinchRun γ p.1 p.2))

example (g : Geometry) : (branchView g).1 = g.full := rfl
example (e : E) (t : ℝ≥0) (h : e.remaining t = none) (n : ℕ) :
    postMap e t n = id := by simp [postMap, h]

end CriticalFK.S05
