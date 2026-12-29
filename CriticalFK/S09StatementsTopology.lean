import CriticalFK.S09DefsComparison

noncomputable section
open Set Filter Topology
namespace CriticalFK.S09

/-- E5.2, p.78: explicit uniform small-image path-lifting hypothesis.
from: none (this is the displayed hypothesis, not an asserted theorem). -/
def E5_2 {X : ℕ → Type*} [∀ n, TopologicalSpace (X n)]
    {Y : Type*} [MetricSpace Y] (G : ∀ n, X n → Y) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ x y : X n,
    dist (G n x) (G n y) < δ →
    ∃ p : Path x y, ∀ t, dist (G n (p t)) (G n x) < ε

/-- U5.15a, p.78: all lifts of a compact path-connected set join in each
open buffered preimage neighborhood. General spaces suffice here.
from: E5_2. -/
def U5_15a : Prop :=
  ∀ (X : ℕ → Type) [∀ n, TopologicalSpace (X n)]
    (Y : Type) [MetricSpace Y] (G : ∀ n, X n → Y),
    F06.DenseImages G → F06.UniformLifts G →
    ∀ K U : Set Y, IsCompact K → IsPathConnected K → IsOpen U → K ⊆ U →
      ∃ N : ℕ, ∀ n ≥ N, ∀ x y : X n, G n x ∈ K → G n y ∈ K →
        JoinedIn (G n ⁻¹' U) x y

/-- L5.15, pp.78–79: continuous sphere maps with dense images and uniform
small-image lifts have uniformly nearby homeomorphisms. Reflection remains
allowed. This is F06's full statement.
from: E5_2, U5_15a, X_Whitney, X_Schoenflies.
Repair R4 inserts open complements of CLOSED buffered balls in the proof. -/
def L5_15 : Prop :=
  ∀ (X : ℕ → Type) [∀ n, TopologicalSpace (X n)]
    (Y : Type) [MetricSpace Y], F06.IsTopSphere Y →
    (∀ n, F06.IsTopSphere (X n)) → ∀ G : ∀ n, X n → Y,
      (∀ n, Continuous (G n)) → F06.DenseImages G → F06.UniformLifts G →
      ∃ H : ∀ n, X n ≃ₜ Y, F06.UniformlyNear (fun n x => H n x) G

/-- The sequential/uniform bridge retains EVERY diverging subsequence.
from: compactness of target; E5_2 and E5_3 are the two formulations. -/
def LiftEquivalence : Prop :=
  ∀ (X : ℕ → Type) [∀ n, TopologicalSpace (X n)]
    (Y : Type) [MetricSpace Y] [CompactSpace Y] (G : ∀ n, X n → Y),
      F06.SequentialLifts G ↔ E5_2 G

end CriticalFK.S09
