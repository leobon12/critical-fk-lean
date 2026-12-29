import CriticalFK.S12DefsBridges

noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology Classical BigOperators
namespace CriticalFK.S12

/-- U7.7a exact part, p.113. Outer-rooted iid geometric runs have the
negative-binomial total, mean k, variance 2k, and the exact central phase factor.
No prescribed total inner circumference is conditioned on.
from: D7.7, E3.3, X-GeometricRuns. -/
def U7_7a_exact : Prop :=
  (∀ k l : ℕ, 1 ≤ k →
    (Nat.choose (k + l) k : ℝ) / (k + l) =
      (Nat.choose (k + l - 1) l : ℝ) / k) ∧
  ∀ k : ℕ, 1 ≤ k →
    IsProbabilityMeasure (S08.ringLaw (fun _ => 1) k) ∧
    (∀ runs : List ℕ, (S08.ringLaw (fun _ => 1) k) {runs} =
      ENNReal.ofReal (S08.geometricComposition k runs)) ∧
    (∀ l : ℕ, (S08.ringLaw (fun _ => 1) k) {runs | runTotal runs = l} =
      ENNReal.ofReal ((Nat.choose (k + l - 1) l : ℝ) * (1 / 2 : ℝ) ^ (k + l))) ∧
    (∫ runs, (runTotal runs : ℝ) ∂S08.ringLaw (fun _ => 1) k) = k ∧
    (∫ runs, ((runTotal runs : ℝ) - k) ^ 2 ∂S08.ringLaw (fun _ => 1) k) = 2 * k

/-- U7.7a concentration part, p.113. Uniform relative discrepancies vanish
under the true f_l tilt, including every partial sum and hence every fixed
positive-size chunk. Exact discrepancy residues are not discarded.
from: E3.3, L3.6, L5.10, X-GeometricRuns. -/
def U7_7a_tilt : Prop :=
  (∀ ε : ℝ, 0 < ε → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ k : ℕ, 1 ≤ k →
      (S08.ringLaw (fun _ => 1) k) {runs | S08.RingDiscrepancy runs ε} ≤
        ENNReal.ofReal (C * Real.exp (-c * k))) ∧
  ∀ ε δ a A : ℝ, 0 < ε → 0 < δ → 0 < a → a < A →
    ∃ P₀ : ℝ, ∀ P ≥ P₀, 1 < P → ∀ k : ℕ, (k : ℝ) / P ∈ Icc a A →
      (S08.ringLaw S03.f k) {runs | S08.RingDiscrepancy runs ε} < ENNReal.ofReal δ

/-- U7.7a smooth-factor part, p.113. Actual disk-weight ratios and geometric
ring normalizers have their positive continuous macroscopic limits, uniformly
on interior compacts. This keeps the f_l tilt rather than setting it to one.
from: E3.3, L3.6, L5.10 and the Section 3 f_k asymptotics. -/
def U7_7a_factors : Prop :=
  ∀ a A ε : ℝ, 0 < a → a < A → 0 < ε → ∃ P₀ : ℝ,
    ∀ P ≥ P₀, 1 < P → ∀ k l : ℕ,
      (k : ℝ) / P ∈ Icc a A → (l : ℝ) / P ∈ Icc a A →
      0 < S03.f k ∧ 0 < S03.f l ∧
      |S03.f l / S03.f k - ((k : ℝ) / l) ^ 2| < ε ∧
      |(∑' runs : List ℕ, S08.ringMass S03.f k runs).toReal / S03.f k - 1| < ε

/-- U7.7a, p.113. Exact phase identity and vanishing relative discrepancies
before local projection; true tilt is retained.
from: U7.7a-exact, U7.7a-tilt, U7.7a-factors, E3.3, L3.6, L5.10. -/
def U7_7a : Prop := U7_7a_exact ∧ U7_7a_tilt ∧ U7_7a_factors

/-- L7.8 density-kernel part, p.113. The canonical two-coordinate Cauchy
bridge exists and is unique, with scale pi*t/2 in each coordinate.
from: X-FourierLLT, X-LevyReversal, E5.1. -/
def L7_8_kernel : Prop :=
  ∀ t : ℝ, 0 < t → ∀ z : ℝ × ℝ,
    IsPairBridge (pairBridge t z) t z ∧
    ∀ ν : Measure SidePath, IsPairBridge ν t z → ν = pairBridge t z

/-- L7.8 endpoint part, p.113. Full Z² fluid endpoint LLT, uniformly on
positive compact duration ranges; both signs of each endpoint are allowed.
from: E5.1, L5.10, X-FourierLLT. -/
def L7_8_endpoints : Prop := UniformEndpointLLT ∧ FluidEndpointPositive

/-- L7.8 bridge part, p.113. J1 bridge convergence with varying durations
and endpoints. Raw increments are iid; the discrete coordinates are dependent.
Repair: Fourier domination and endpoint oscillation estimates must be proved,
not inferred solely from the unconditioned weak limit.
from: E5.1, L5.10, X-FourierLLT, X-LevyReversal. -/
def L7_8_bridges : Prop := BridgeConvergence

/-- L7.8, p.113. Uniform full-lattice endpoints and conditional J1 bridges.
The assertion is asymptotic interior support, not positivity of all integer
coordinates for a fixed finite admissible mosaic.
from: L7.8-kernel, L7.8-endpoints, L7.8-bridges. -/
def L7_8 : Prop := L7_8_kernel ∧ L7_8_endpoints ∧ L7_8_bridges

end CriticalFK.S12
