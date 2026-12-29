import CriticalFK.S09StatementsOccurrences
import CriticalFK.S09StatementsTours
import CriticalFK.S09StatementsMass
import CriticalFK.S09StatementsExactVolume
import CriticalFK.S09StatementsCounting
import CriticalFK.S09StatementsFluctuation
import CriticalFK.S09StatementsSearch

noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal Classical
namespace CriticalFK.S09

/-- Finite side/height representatives from the exact finite contact types
at a fixed frontier. The cover is allowed to depend on the frontier and point.
from: D5_2, L5_5, D5_B. -/
def FiniteContactCover : Prop :=
  ∀ (D : Type) (b : S07.Branch D), LabelInput b → S07.Polarity (S07.branchPath b) →
    ∀ (t : ℝ≥0) post z, (t : ℝ≥0∞) < (S07.branchPath b).1 →
      (post = false → 0 < t) → ∃ K : Finset (S07.Side × ℝ),
        branchFrontierFiber b t post z ⊆ (K : Set (S07.Side × ℝ))

/-- Controlled sphere tiling construction at each fixed accuracy. This is
the still-open construction isolated by F06; its theorem is not imported.
from: U5_15a, X_Whitney (or flag triangulation/Euler), X_Schoenflies. -/
def SphereRecovery : Prop :=
  ∀ (X : ℕ → Type) [∀ n, TopologicalSpace (X n)]
    (Y : Type) [MetricSpace Y], F06.IsTopSphere Y →
    (∀ n, F06.IsTopSphere (X n)) → ∀ G : ∀ n, X n → Y,
      (∀ n, Continuous (G n)) → F06.DenseImages G → F06.UniformLifts G →
      ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N,
        ∃ H : X n ≃ₜ Y, ∀ x, dist (H x) (G n x) < ε

/-- General diagonal selection, including arbitrary early indices.
from: F06.select_near_homeomorphisms (proved, no new assumption). -/
def HomeomorphismSelection : Prop :=
  ∀ (X : ℕ → Type) [∀ n, TopologicalSpace (X n)]
    (Y : Type) [MetricSpace Y] (G : ∀ n, X n → Y),
    (∀ n, Nonempty (X n ≃ₜ Y)) →
    (∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N,
      ∃ H : X n ≃ₜ Y, ∀ x, dist (H x) (G n x) < ε) →
    ∃ H : ∀ n, X n ≃ₜ Y, F06.UniformlyNear (fun n x => H n x) G

/-- Coordinate compatibility only; no stochastic or geometric comparison.
from: ST2/ST3 Riemann sphere and the standard stereographic homeomorphism. -/
def TargetSphereTopology : Prop := F06.IsTopSphere ST3.Sphere

end CriticalFK.S09
