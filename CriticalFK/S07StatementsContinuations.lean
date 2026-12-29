import CriticalFK.S07DefsRecursiveLaws
import CriticalFK.S10DefsCLE
import CriticalFK.S43Defs

noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.S07

def NodeClauses (s c : ℝ) : Prop :=
  NodeGeometry (recursiveCoupling s c) c ∧ NodeField (recursiveCoupling s c) c ∧ LoopsSurvive (recursiveCoupling s c) c


/-- P5.7a, pp.63–64: the full signed exploration has constant-data fresh
complementary GFFs; completed positive loops have ±2λ-shifted fillings.
The trunk is measurable from signed CLE, so revealing it does not bias them.
One family `signedExplorationFamily`, measurable jointly in the constant, both marks and
the field, has the specification for every constant and every pair of distinct marks.
from: P5_3, X-MSW-CPI Proposition 5.3 and proof, X-WangWu. -/
def P5_7a : Prop := Measurable signedExplorationFamily ∧ ∀ c : ℝ,
  (S43.FairLabels dWin c ∧ S43.LayerIsLoops dWin c) ∧ ∀ x y : ℂ,
    x ∈ S04.boundaryCircle → y ∈ S04.boundaryCircle → x ≠ y →
    SignedExplorationSpec c x y (signedExploration c x y)

/-- Countable assembly and recursive marginal integration, separated from
proxy covariance. Constants are inherited from one J and accumulate ±2λ.
Children are addressed by the jumps of the length paths, and the law of the length
path of every node is part of the statement.
from: P5_3, L5_6b, P5_7a, X-WangWu target independence, kernel extension. -/
def CountableConstruction : Prop :=
  (∀ z ∈ F04.positiveQuadrant, ∀ c, CountableContinuation z c) ∧
  (∀ s c : ℝ, 0 < s → IsRecursiveCoupling s c (recursiveCoupling s c) ∧ TreeMarkedLaw s (recursiveCoupling s c) c) ∧
  ∀ s c : ℝ, 0 < s → NodeClauses s c

/-- P5.7, pp.63–65: countably many compatible full branches use one independent
auxiliary GFF, including tours and intrinsic clock; fresh child continuations
have the corner path law of a fresh uniform split and retain the abstract marked
disk kernels under ancestor-length conditioning.
from: P5_3, L5_6b, P5_7a, CountableConstruction, X-MSW-CPI, X-WangWu. -/
def P5_7 : Prop :=
  (∀ z ∈ F04.positiveQuadrant, ∀ c, CountableContinuation z c) ∧
  (∀ s c : ℝ, 0 < s → IsRecursiveCoupling s c (recursiveCoupling s c) ∧
    TreeMarkedLaw s (recursiveCoupling s c) c) ∧
  (∀ c x y, x ∈ S04.boundaryCircle → y ∈ S04.boundaryCircle → x ≠ y →
    SignedExplorationSpec c x y (signedExploration c x y)) ∧
  ∀ s c : ℝ, 0 < s → NodeClauses s c

/-- P5.7b, p.65: countably many typical targets transfer the proxy rule to
prescribed targets and every iterated child. Derivative weights belong to the
TOTAL map into the ancestor; there is no per-generation distortion product.
Within one branch: all cut disks and the remaining disks just after the cuts, and the
remaining disk at each fixed time.
from: L4.5, L4.9, P4.10, E4.1, P5_3, L5_6b, P5_7a, P5_7, X-Devlin. -/
def P5_7b : Prop :=
  (∀ z ∈ F04.positiveQuadrant,
    (∀ᵐ p ∂cutLaw z, BranchProxy (cutReadout 2 p)) ∧
    ∀ t : ℝ≥0, ∀ᵐ p ∂cutLaw z, PostProxy (cutReadout 2 p) t) ∧
  (∀ s c : ℝ, 0 < s → ∀ᵐ w ∂recursiveCoupling s c, RecursiveProxy c w) ∧
  ∀ (F G : ℂ → ℂ), DifferentiableOn ℂ F IGBlueprint.D →
    DifferentiableOn ℂ G IGBlueprint.D → G '' IGBlueprint.D ⊆ IGBlueprint.D →
    ∀ z ∈ IGBlueprint.D,
      Real.rpow ‖deriv (F ∘ G) z‖ (S06.xi0 * (S06.Q0 - 2)) =
        Real.rpow ‖deriv F (G z)‖ (S06.xi0 * (S06.Q0 - 2)) *
        Real.rpow ‖deriv G z‖ (S06.xi0 * (S06.Q0 - 2))

def R_launch : Prop := ∀ z ∈ F04.positiveQuadrant, ∀ c, ∀ R, AdmissibleProtocol R →
  AEMeasurable (fun w : (S05.MarkedD × Fld dWin) × (ℕ → ℝ) =>
    launchFamily w.1.1 c w.1.2 w.2 R) ((signedInputLaw z c).prod freshUniforms) ∧
  ∀ᵐ w ∂(signedInputLaw z c).prod freshUniforms,
    LaunchEquations w.1.1 c w.1.2 w.2 R (launchFamily w.1.1 c w.1.2 w.2 R)

def R_lists : Prop := ∀ z ∈ F04.positiveQuadrant, ∀ c, CompatibleLists z c

def R_fork : Prop := ∀ z ∈ F04.positiveQuadrant, ∀ c, ForkContinuation z c

def R_coupling : Prop := ∀ s c : ℝ, 0 < s → IsRecursiveCoupling s c (recursiveCoupling s c)

def R_marked : Prop := ∀ s c : ℝ, 0 < s → TreeMarkedLaw s (recursiveCoupling s c) c

def R_nodes : Prop := ∀ s c : ℝ, 0 < s → NodeClauses s c

end CriticalFK.S07
