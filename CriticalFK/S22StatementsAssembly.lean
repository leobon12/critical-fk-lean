import CriticalFK.S22StatementsAddress
import CriticalFK.S22StatementsJoint
import CriticalFK.S22StatementsIntegration
import CriticalFK.S22StatementsEqualityRepair
import CriticalFK.S22StatementsShell

noncomputable section
open MeasureTheory Filter
open scoped BigOperators ENNReal Topology Classical
namespace CriticalFK.S22

/-- Allocation-exception part of L11.8, pp.204–205. from: fair-binomial
Chernoff bound. The union bound applies before the other tests. -/
def AllocationException : Prop :=
  ∀ (m : ℕ) (s : Fin m → ℕ),
    (∑ i, F10.atypicalAllocationMass (s i)) ≤
      ∑ i, ENNReal.ofReal (2 * Real.exp (-(s i : ℝ)/8))

/-- Explicit entropy domination for the allocation exceptions, p.205.
from: AllocationException, E11.1, L11.2. Covers the quadratic upper entropy
envelope coming from O(N) leaves and O(N) levels; constants precede N. -/
def AllocationEntropyException : Prop :=
  ∀ c C B : ℝ, 0 < c → 0 < C → 0 < B →
  ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ (m : ℕ) (s : Fin m → ℕ),
    (m : ℝ) ≤ C*(N:ℝ)^2 → (∀ i, Real.exp (c*N) ≤ s i) →
    ENNReal.ofReal (Real.exp (B*N+C*(N:ℝ)^2)) *
      (∑ i, F10.atypicalAllocationMass (s i)) ≤ ENNReal.ofReal (Real.exp (-B*N))

/-- Single-window part of U11.5a, p.206. from: L11.4, U11.4a, L11.3.
It is separate so a top-level window needs no second selected window. -/
def U11_5a_single : Prop := SingleWindowGeometry

/-- Original-minor version of E11.14, p.206. from: P11.10, E11.14.
The signed loss is not silently truncated inside the printed lower bound. -/
def E11_14_full : Prop := E11_14

/-- Strong form of the full L11.12 summation: EVERY deterministic lower gain
can be used, simultaneously for all codes. from: JointLaminarBound,
SummedLaminarBound, E11.18, U11.5e, L11.3, ShellBinSummation.
No formula with a position-dependent gain is taken outside its integral. -/
def DeterministicCodeGain (F : ℕ → ℕ → ℝ → ℝ → ℝ → ℝ → AddressFamily) : Prop :=
  ∀ lambda θ β A a : ℝ, 0 < lambda → lambda < 1/2 → 2*lambda < θ → θ < β →
    β < 1 → 0 < A → 0 < a →
  ∃ Cs : ℝ, 0 < Cs ∧ ∃ R₀ : ℕ, 64 ≤ R₀ ∧
  ∀ d R : ℕ, R₀ ≤ R → ∀ tolerance : ℝ, 0 < tolerance →
    let Q := F d R lambda θ β tolerance
    ∃ η : ℕ → ℝ, (∀ n, 0 ≤ η n) ∧ Tendsto η atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, ∀ c ∈ Q.keep n, ∀ G : ℝ, G ≤ Q.gain lambda θ n c →
        Q.mainMass A a n c ≤ ENNReal.ofReal (Real.exp
          (-G+Cs*Q.V n c/Real.log R+η n*((Q.scales n).N+Q.V n c)))

end CriticalFK.S22
