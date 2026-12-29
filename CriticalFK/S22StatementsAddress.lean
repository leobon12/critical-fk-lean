import CriticalFK.S22DefsAddressFamily
import CriticalFK.S20DefsEntropy
import CriticalFK.S19StatementsGeometry

/-! The model-facing family parameter is the S21 enumeration of retained
preliminary codes (including exact representatives and sharing partitions).
It is DATA, not an assumption of the estimates below. These are predicates of
that designated enumeration, not theorems quantified over arbitrary fake
enumerations. -/
noncomputable section
open MeasureTheory Filter
open scoped BigOperators ENNReal Topology Classical
namespace CriticalFK.S22

/-- E11.19, p.209. Positive lifted mass forces counting-measure mass at least
p exp(d τ(b−1)N−B'N). from: E10.1. General measure-theoretic statement, keeping
ordered repeated addresses and the source law separate from its lift. -/
def E11_19 : Prop :=
  ∀ (X : Type) [MeasurableSpace X] (P : Measure X), IsProbabilityMeasure P →
  ∀ (E : Set X) (bad : X → Finset ℕ) (d : ℕ) (N τ b B p : ℝ),
    MeasurableSet E → (∀ t : ℕ, MeasurableSet {x | t ∈ bad x}) →
    0 < p → 0 < N →
    ENNReal.ofReal (Real.exp (-B*N)) ≤ P E →
    (∀ x ∈ E, Real.exp (τ*(b-1)*N) ≤ (bad x).card) →
  ∀ A : Set (X × (Fin d → ℕ)), MeasurableSet A →
    ENNReal.ofReal p ≤ S20.badAddressLift P E bad d A →
    ENNReal.ofReal (p * Real.exp ((d:ℝ)*τ*(b-1)*N-B*N)) ≤
      (P.prod (Measure.count : Measure (Fin d → ℕ))) A

/-- U11.6a, p.210. The surplus-node inequality for components rooted at
bases. from: L11.4, L11.5. General arithmetic plus its S21 graph instance;
isolated vertices, repeated base labels, parallel rows and loops are allowed. -/
def U11_6a : Prop :=
  (∀ v c u d : ℕ, c+u ≤ d → 2*c ≤ v →
    (1/2:ℝ) * max ((v+u:ℕ)-2*(d:ℝ)) 0 ≤ (v:ℝ)/2-c) ∧
  (∀ (n m J j : ℕ) (D : S21.EqualityData n m) (r : ℝ),
    D.Valid J → j ≤ J → 0 < r →
    (1/2:ℝ) * max ((D.leaves.nodes r j).card-2*(D.bases.card:ℝ)) 0 ≤
      (D.v r j : ℝ)/2-D.c r j)

/-- Full L11.12 model-facing estimate, pp.208–209. The same deterministic
error works for every retained code and unbounded V. from: JointLaminarBound,
SummedLaminarBound, U11.5d, E11.18, U11.5e, L11.3, ShellBinSummation.
F d R lambda theta beta tolerance is the actual code enumeration, with all
forced choices and partitions already present in AddressFamily.mainMass. -/
def L11_12 (F : ℕ → ℕ → ℝ → ℝ → ℝ → ℝ → AddressFamily) : Prop :=
  ∀ lambda θ β A a : ℝ, 0 < lambda → lambda < 1/2 → 2*lambda < θ → θ < β →
    β < 1 → 0 < A → 0 < a →
  ∃ Cs : ℝ, 0 < Cs ∧ ∃ R₀ : ℕ, 64 ≤ R₀ ∧
  ∀ d R : ℕ, R₀ ≤ R → ∀ tolerance : ℝ, 0 < tolerance →
    let Q := F d R lambda θ β tolerance
    ∃ η : ℕ → ℝ, (∀ n, 0 ≤ η n) ∧ Tendsto η atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, ∀ c ∈ Q.keep n,
        Q.mainMass A a n c ≤ ENNReal.ofReal (Real.exp
          (-Q.gain lambda θ n c+Cs*Q.V n c/Real.log R+
            η n*((Q.scales n).N+Q.V n c)))

/-- Explicit alias retained for users distinguishing the full and finite forms. -/
abbrev L11_12_full := L11_12

/-- E11.20, p.210. Retained-code integrated mass has equality gain, one
bit per nonsingleton and 3lambda/2 per covered singleton. from: L11.1, L11.3,
L11.4, L11.5, L11.7, P11.10, L11.11, L11.12_full, E11.7, E11.8.
The cost is the infimum over exact representatives, not a random exponent.
Cpath,Cshell are the fixed auxiliary constants; their entries are explicit. -/
def E11_20 (F : ℕ → ℕ → ℝ → ℝ → ℝ → ℝ → AddressFamily)
    (Cpath Cshell : ℝ) : Prop :=
  ∀ lambda θ β A a : ℝ, 0 < lambda → lambda < 1/2 → 2*lambda < θ → θ < β →
    β < 1 → 0 < A → 0 < a →
  ∃ Cs : ℝ, 0 < Cs ∧ ∀ d : ℕ, ∃ C : ℝ, 0 < C ∧
  ∃ R₀ : ℕ, 64 ≤ R₀ ∧ ∀ R : ℕ, R₀ ≤ R → ∀ tolerance : ℝ, 0 < tolerance →
    let Q := F d R lambda θ β tolerance
    ∃ η : ℕ → ℝ, (∀ n, 0 ≤ η n) ∧ Tendsto η atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, ∀ c ∈ Q.keep n,
        Q.mass lambda A a Cpath Cshell n c ≤ ENNReal.ofReal (Real.exp
          (-Q.cost lambda n c+C*(tolerance+(R:ℝ)⁻¹)*((Q.scales n).N+Q.V n c)+
            Cs*Q.V n c/Real.log R+η n*((Q.scales n).N+Q.V n c)))

/-- E11.21, p.210. Entropy minus integrated cost, uniformly for every total
count. from: E11.4, E11.7, E11.9, E11.20, U11.6a, E11.1.
The absolute CN constant precedes d; the tunable error precedes ALL codes/V.
The family argument here is for the fixed cuts aPlus,bMinus,b. -/
def E11_21 (F : ℕ → ℕ → ℝ → ℝ → ℝ → ℝ → AddressFamily)
    (aPlus bMinus b A a Cpath Cshell : ℝ) : Prop :=
  1 < aPlus → aPlus < bMinus → bMinus < b → 0 < A → 0 < a →
  ∃ C : ℝ, 0 < C ∧ ∀ d : ℕ, ∀ ε' : ℝ, 0 < ε' →
    ∃ (lambda θ β tolerance : ℝ) (R : ℕ),
      0 < lambda ∧ lambda < 1/2 ∧ 2*lambda < θ ∧ θ < β ∧ β < 1 ∧
      0 < tolerance ∧ 64 ≤ R ∧
      let Q := F d R lambda θ β tolerance
      ∃ η : ℕ → ℝ, (∀ n, 0 ≤ η n) ∧ Tendsto η atTop (𝓝 0) ∧
        ∀ᶠ n in atTop, ∀ v : ℕ,
          let N := (Q.scales n).N
          let V := Real.log R*v
          Q.countMass lambda A a Cpath Cshell n v ≤ ENNReal.ofReal (Real.exp
            (addressExponent C d aPlus bMinus b N V+ε'*(N+V)+η n*(N+V)))

/-- The final contradiction as a separate proof-sized step, pp.209–210.
from: E11.19, E11.20, E11.21, D10.8, L10.4, L11.1–L11.5, L11.7,
L11.8, L11.12_full. This is the actual S19 bad-grid experiment and full range;
no bad-grid estimate or any S22 statement is a hypothesis. -/
def AddressContradiction (E : S19.SegmentExperiment) : Prop :=
  ∀ (e : S19.Exponents) (c : S19.Buffers),
    e.Admissible E.xi → c.Admissible → ∀ B C : ℝ, 0 < B → 0 < C →
    ∃ A P₀ : ℝ, 0 < A ∧ 1 < P₀ ∧ ∃ N₀ : ℕ, ∀ P ≥ P₀,
      ∀ p k N, N₀ ≤ N → S19.TestedRange e C P p k N →
      (E.realization p).law {x | ¬ S19.BadTimeSuccess (E.geometry p x) e c
        (S18.scale E.quantiles P) (F14.segmentBudget p) k N} ≤
          ENNReal.ofReal (A*Real.exp (-B*N))

/-- P11.13, pp.209–210. Completes precisely Proposition 10.9 with every
prescribed failure exponent and the original quantifier order.
from: AddressContradiction (assembled from the listed §11 steps above). -/
def P11_13 (E : S19.SegmentExperiment) : Prop := S19.P10_9 E

end CriticalFK.S22
