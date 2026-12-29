import CriticalFK.S07DefsEndpoints
import CriticalFK.S07DefsGood
import Mathlib.Topology.Order.MonotoneConvergence

noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.S07

/-- Bounded-horizon J1 via common increasing homeomorphisms. The measurable
space remains F04/S05's coordinate sigma-algebra. Endpoint horizons must be
continuity points when used to define local J1. -/
def J1On (H : ℝ≥0) (w : ℕ → ℝ≥0 → ℝ × ℝ) (v : ℝ≥0 → ℝ × ℝ) : Prop :=
  ∃ l : ℕ → ℝ≥0 ≃o ℝ≥0,
    (∀ n, l n H = H) ∧
    ∀ ε > 0, ∀ᶠ n in atTop, ∀ t ≤ H,
      |((l n t : ℝ≥0) : ℝ) - t| < ε ∧ dist (w n (l n t)) (v t) < ε

def LocalJ1 (w : ℕ → RawPath) (v : RawPath) : Prop :=
  ∀ H : ℝ≥0, ContinuousAt v.val H → J1On H (fun n => (w n).val) v.val

def J1Continuous (F : RawPath → ℝ) : Prop :=
  ∀ w v, LocalJ1 w v → Tendsto (fun n => F (w n)) atTop (𝓝 (F v))

def PathWeakLimit (μ : ℕ → Measure RawPath) (ν : Measure RawPath) : Prop :=
  ∀ F : RawPath → ℝ, Measurable F → J1Continuous F →
    Bornology.IsBounded (range F) →
    Tendsto (fun n => ∫ w, F w ∂μ n) atTop (𝓝 (∫ w, F w ∂ν))

def UniformClosed (f : ℕ → ℂ → ℂ) (g : ℂ → ℂ) : Prop :=
  ∀ ε > 0, ∀ᶠ n in atTop, ∀ z ∈ Metric.closedBall (0 : ℂ) 1,
    dist (f n z) (g z) < ε

/-- Noncollapsed, univalent actual interior map. Boundary injectivity is not
included: it is exactly the later contact theorem. -/
def Noncollapsed (f : ℂ → ℂ) : Prop :=
  ContinuousOn f (Metric.closedBall 0 1) ∧ DifferentiableOn ℂ f IGBlueprint.D ∧
    Set.InjOn f IGBlueprint.D

def childDiameter (c : S05.PinchDisk S05.D) : ℝ≥0∞ :=
  Metric.ediam (c.chart '' Metric.closedBall (0 : ℂ) 1)

def postDiameter (b : CriticalBranch) (t : ℝ≥0) : ℝ≥0∞ :=
  match b.exploration.remaining t with
  | none => 0
  | some c => Metric.ediam (c.chart '' Metric.closedBall (0 : ℂ) 1)

def compactWindow (b : CriticalBranch) (H : ℝ≥0) (ε M : ℝ) : Prop :=
  S05.CompactSurvival b.exploration.lengths b.exploration.lifetime H ε M

/-- Past-only threshold selection, with strict pre/post and signed-size tests.
An empty set returns infinity, never a spurious selected time zero. -/
structure JumpTest where
  horizon : ℝ≥0
  threshold : ℝ
  preSet : Set (ℝ × ℝ)
  postSet : Set (ℝ × ℝ)
  sizeSet : Set ℝ
  side : Side

def selectedStop (q : JumpTest) (v : CornerPath) : ℝ≥0∞ :=
  ⨅ t : {t : ℝ≥0 // t ≤ q.horizon ∧ IsJump v (t, q.side) ∧
    q.threshold < |sideJump v q.side t| ∧
    F04.translatedPath (0, 0) v.2 t ∈ q.postSet ∧
    Function.leftLim v.2.val t ∈ q.preSet ∧ sideJump v q.side t ∈ q.sizeSet},
      (t.val : ℝ≥0∞)

def AdmissibleTest (q : JumpTest) : Prop :=
  0 < q.threshold ∧ IsOpen q.preSet ∧ IsOpen q.postSet ∧ IsOpen q.sizeSet ∧
    IsCompact (closure q.preSet) ∧ IsCompact (closure q.postSet) ∧
    closure q.preSet ⊆ F04.positiveQuadrant ∧ closure q.postSet ⊆ F04.positiveQuadrant

/-- A matched jump keeps its actual field, root, boundary measure and entire
closure map. S04's product topology is weak distribution × weak measures. -/
def ChildConverges (c : ℕ → S05.PinchDisk S05.D) (d : S05.PinchDisk S05.D) : Prop :=
  Tendsto (fun n => (c n).time) atTop (𝓝 d.time) ∧
  Tendsto (fun n => (c n).perimeter) atTop (𝓝 d.perimeter) ∧
  (∀ᶠ n in atTop, (c n).positive = d.positive ∧ (c n).side = d.side) ∧
  Tendsto (fun n => (c n).disk) atTop (𝓝 d.disk) ∧ UniformClosed (fun n => (c n).chart) d.chart

def retainedChildren (b : CriticalBranch) (H : ℝ≥0) (δ : ℝ) : Set ℕ :=
  {j | ∃ c, b.exploration.offspring j = some c ∧ c.time ≤ H ∧ δ < c.perimeter}

/-- Bijective finite threshold matching rules out spurious duplicated limit
children. All choices may be arbitrary outside the eventual matching event. -/
def FiniteChildrenConverge (b : ℕ → CriticalBranch) (c : CriticalBranch) : Prop :=
  ∀ H : ℝ≥0, 0 < H → (H : ℝ≥0∞) < c.exploration.lifetime →
    ContinuousAt c.exploration.lengths.val H → ∀ δ > 0,
    (∀ j d, c.exploration.offspring j = some d → d.perimeter ≠ δ) →
    ∃ m : ℕ → ℕ → ℕ,
      (∀ᶠ n in atTop, Set.BijOn (m n) (retainedChildren c H δ)
        (retainedChildren (b n) H δ)) ∧
      ∀ j ∈ retainedChildren c H δ, ∀ d, c.exploration.offspring j = some d →
        ∃ ds : ℕ → S05.PinchDisk S05.D,
          (∀ᶠ n in atTop, (b n).exploration.offspring (m n j) = some (ds n)) ∧
          ChildConverges ds d ∧
          ∀ post, c.exploration.remaining d.time = some post →
            ∃ ps : ℕ → S05.Component S05.D,
              (∀ᶠ n in atTop, (b n).exploration.remaining (ds n).time = some (ps n)) ∧
              Tendsto (fun n => ((ps n).disk, (ps n).target)) atTop
                (𝓝 (post.disk, post.target)) ∧
              UniformClosed (fun n => (ps n).chart) post.chart

/-- Topological convergence only. It does not assume contacts, probability
laws, noncollapse, CLE identification, or conditional independence. -/
def LocalBranchConverges (b : ℕ → CriticalBranch) (c : CriticalBranch) : Prop :=
  FiniteChildrenConverge b c ∧
  LocallyUniform (fun n => (b n).exploration.geometry.driver) c.exploration.geometry.driver ∧
  LocallyUniform (fun n => (b n).exploration.geometry.force) c.exploration.geometry.force ∧
  Tendsto (fun n => ((b n).parent.disk, (b n).parent.target)) atTop
    (𝓝 (c.parent.disk, c.parent.target)) ∧
  (∀ H : ℝ≥0, (H : ℝ≥0∞) < c.exploration.lifetime →
    ContinuousAt c.exploration.lengths.val H →
    ∃ l : ℕ → ℝ≥0 ≃o ℝ≥0, (∀ n, l n H = H) ∧
      ∀ ε > 0, ∀ᶠ n in atTop, ∀ t ≤ H,
        |((l n t : ℝ≥0) : ℝ) - t| < ε ∧
        dist ((b n).exploration.lengths.val (l n t)) (c.exploration.lengths.val t) < ε ∧
        dist ((b n).exploration.geometry.trunk (l n t)) (c.exploration.geometry.trunk t) < ε) ∧
  (∀ j d, c.exploration.offspring j = some d →
    ∃ k : ℕ → ℕ, ∃ ds : ℕ → S05.PinchDisk S05.D,
      (∀ n, (b n).exploration.offspring (k n) = some (ds n)) ∧ ChildConverges ds d) ∧
  (∀ t : ℚ, 0 ≤ t → ENNReal.ofReal (t : ℝ) < c.exploration.lifetime →
    ∀ d, c.exploration.remaining (Real.toNNReal t) = some d →
      ∃ ds : ℕ → S05.Component S05.D,
        (∀ᶠ n in atTop, (b n).exploration.remaining (Real.toNNReal t) = some (ds n)) ∧
        Tendsto (fun n => ((ds n).disk, (ds n).target)) atTop (𝓝 (d.disk, d.target)) ∧
        UniformClosed (fun n => (ds n).chart) d.chart)

/-- The common coupling space: samples of the approximating cuts and one sample of
the limit. All records are READ from it (`approxBranch`, `limitBranch`), so the limit
is an actual readout by construction and "almost surely" has its usual meaning. -/
abbrev LimitSample := (ℕ → CutSample) × CutSample

def approxBranch (γ : ℕ → ℝ) (w : LimitSample) (n : ℕ) : CriticalBranch :=
  cutReadout (γ n) (w.1 n)

def limitBranch (w : LimitSample) : CriticalBranch := cutReadout 2 w.2

def excursionCode (e : Option (ℝ≥0 × ℝ≥0)) : ℕ × ℝ≥0 × ℝ≥0 :=
  match e with | none => (0,0,0) | some p => (1,p.1,p.2)

/-- A coupling of the subcritical cuts at `(γ n, starts n)` with a limit. The
capacity-parametrized full curves and the recorded excursion enumeration are retained
jointly with fields, maps and lengths. No terminal quantum duration convergence, no
law, contact rule, simplicity or independence of the limit is required. -/
def CoupledLimit (γ : ℕ → ℝ) (starts : ℕ → ℝ × ℝ) (Q : Measure LimitSample) : Prop :=
  IsProbabilityMeasure Q ∧ (∀ n, Q.map (fun w => w.1 n) = cutSampleLaw (γ n) (starts n)) ∧
  AEMeasurable limitBranch Q ∧
  ∀ᵐ w ∂Q, LocalBranchConverges (approxBranch γ w) (limitBranch w) ∧
    LocallyUniform (fun n => (approxBranch γ w n).exploration.geometry.full)
      (limitBranch w).exploration.geometry.full ∧
    ∀ j, Tendsto (fun n =>
        excursionCode ((approxBranch γ w n).exploration.geometry.excursion j)) atTop
      (𝓝 (excursionCode ((limitBranch w).exploration.geometry.excursion j)))

def GoodSequence (γ : ℕ → ℝ) (z : ℕ → ℝ × ℝ) (w : ℝ × ℝ) : Prop :=
  (∀ n, GoodSplit (γ n) (z n)) ∧ Tendsto γ atTop (𝓝 2) ∧
    Tendsto z atTop (𝓝 w) ∧ w ∈ F04.positiveQuadrant

/-- Existential convergence hypothesis, not the assertion L5.4 itself. The limit is
given by the coupling `Q`; its branch is `limitBranch w`. -/
def IsGeometricLimit (z : ℝ × ℝ) (Q : Measure LimitSample) : Prop :=
  Q.map (fun w => branchPath (limitBranch w)) = cornerLaw z ∧
    ∃ γ starts, GoodSequence γ starts z ∧ CoupledLimit γ starts Q

example (γ : ℕ → ℝ) (z : ℕ → ℝ × ℝ) (Q : Measure LimitSample) (h : CoupledLimit γ z Q) :
    IsProbabilityMeasure Q := h.1
example : excursionCode none = (0,0,0) := rfl

end CriticalFK.S07
