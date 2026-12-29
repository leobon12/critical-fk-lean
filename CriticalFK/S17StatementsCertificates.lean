import CriticalFK.S17DefsJoining

noncomputable section
open Set Filter MeasureTheory Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.S17

/-- D9.certificates, p.160: fixed-protection diagonal closure, symmetry and
completed-law measurable budget events. No compact minimizer after the outer
infimum is asserted. Closed range coordinates use the countable hit sigma algebra.
from: D7.3, L7.4, D9.1. -/
def D9_certificates : Prop :=
  (∀ (Ω : Type) (O : Window) (W : ℕ → Type) (E : PassageData Ω O W)
    (ω : Ω) (K : Set O) (x y : O) (t : ℝ≥0),
    IsCompact K →
    (∀ ε : ℝ≥0, 0 < ε → ProtectedCertificate E ω K x y (t + ε)) →
      ProtectedCertificate E ω K x y t) ∧
  (∀ (Ω : Type) (O : Window) (W : ℕ → Type) (E : PassageData Ω O W),
    Splicing E → E.PositiveUnits → ∀ (ω : Ω) (U : Set O) (x y : O),
      F_U E ω U x y = F_U E ω U y x) ∧
  (∀ (Ω : Type) [MeasurableSpace Ω] [StandardBorelSpace Ω] (O : Window)
    (W : ℕ → Type) (E : PassageData Ω O W), MeasurableReader E →
    ∀ (U : Set O), IsOpen U → ∀ (t : ℝ≥0∞) (Λ : Measure (Ω × O × O)),
    IsProbabilityMeasure Λ →
      NullMeasurableSet {z | F_U E z.1 U z.2.1 z.2.2 < t} Λ)

/-- E9.3, p.160: every finite upper factor dominates certificate infima by the
internal reference distance. Quantification over U,x,y is inside ONE a.s. event.
from: D9.1, D9.certificates, L2.10. -/
def E9_3 : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (O : Window) (W : ℕ → Type)
    (μ : Measure Ω) (E : PassageData Ω O W) (D : Ω → P02.Distance O),
    Splicing E → E.PositiveUnits →
    (∀ᵐ ω ∂μ, P02.IsLocalLengthMetric (D ω)) →
    ∀ C : ℝ≥0, Upper μ E D C → ∀ᵐ ω ∂μ,
      ∀ (U : Set O), IsOpen U → ∀ x y : O, SameComponent U x y →
        F_U E ω U x y ≤ (C : ℝ≥0∞) * P02.internalDistance (D ω) U x y

/-- L9.4 joining, p.160: a protected separator joins arbitrary free-endpoint
certificates. No arbitrary specified lattice endpoint is attached.
from: D9.certificates, U9.small-circuits, U9.mesh. -/
def L9_4_join : Prop :=
  ∀ (Ω : Type) (O : Window) (W : ℕ → Type) (E : PassageData Ω O W),
    Splicing E → E.PositiveUnits → E.DivergingUnits → ∀ ω : Ω,
    VanishingEdgeMesh E ω → SmallCircuitsAt E ω →
    ∀ U : Set O, IsOpen U → ∀ x y z : O,
      F_U E ω U x z ≤ F_U E ω U x y + F_U E ω U y z

/-- L9.4 continuity, p.160: on each component F_U is finite, symmetric and
jointly continuous, and uniformly continuous on compact endpoint sets.
No positive lower factor is required. from: E9.3, L9_4_join,
D9.certificates, L2.10. -/
def L9_4_continuity : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (O : Window) (W : ℕ → Type)
    (μ : Measure Ω) (E : PassageData Ω O W) (D : Ω → P02.Distance O),
    Splicing E → E.PositiveUnits → E.DivergingUnits →
    (∀ᵐ ω ∂μ, P02.IsLocalLengthMetric (D ω) ∧
      VanishingEdgeMesh E ω ∧ SmallCircuitsAt E ω) →
    ∀ C : ℝ≥0, Upper μ E D C → ∀ᵐ ω ∂μ,
      ∀ U : Set O, IsOpen U → ∀ x ∈ U,
        (∀ y ∈ connectedComponentIn U x, ∀ z ∈ connectedComponentIn U x,
          F_U E ω U y z < ∞ ∧ F_U E ω U y z = F_U E ω U z y) ∧
        ContinuousOn (fun p : O × O => F_U E ω U p.1 p.2)
          ((connectedComponentIn U x) ×ˢ (connectedComponentIn U x)) ∧
        ∀ K : Set (O × O), IsCompact K →
          K ⊆ (connectedComponentIn U x) ×ˢ (connectedComponentIn U x) →
          UniformContinuousOn (fun p : O × O => (F_U E ω U p.1 p.2).toReal) K

/-- L9.4 ordered-port clause, p.160: surgery inside the fixed joining margin
retains the concatenated chronological instruction. A port-constrained distance
is NOT asserted to satisfy an unconstrained triangle inequality.
from: L9_4_join, U9.small-circuits, D9.certificates. -/
def L9_4_ports : Prop :=
  ∀ (Ω : Type) (O : Window) (W : ℕ → Type) (E : PassageData Ω O W),
    Splicing E → E.PositiveUnits → E.DivergingUnits → ∀ ω : Ω,
    VanishingEdgeMesh E ω → SmallCircuitsAt E ω →
    ∀ (U K₁ K₂ V : Set O) (x y z : O) (t u : ℝ≥0) (p q : PortInstruction O),
    IsOpen U → K₁ ⊆ U → K₂ ⊆ U → IsCompact (closure V) → closure V ⊆ U →
    JoinMargin p q y V →
    PortCertificate E ω K₁ x y t p → PortCertificate E ω K₂ y z u q →
    ∃ K : Set O, IsCompact K ∧ K ⊆ U ∧
      ∀ η : ℝ≥0, 0 < η → PortCertificate E ω K x z (t + u + η) (appendPorts p q)

/-- L9.4, p.160, full printed lemma. from: E9.3, L9_4_join,
L9_4_continuity, L9_4_ports. -/
def L9_4 : Prop := E9_3 ∧ L9_4_join ∧ L9_4_continuity ∧ L9_4_ports

/-- U9.factor-order, p.160: a finite upper factor bounds the nonnegative lower
optimum. Nonempty ordinary open patches contain distinct nearby points.
from: D9.1, U9.optima, L2.10. -/
def U9_factor_order : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (O : Window) (W : ℕ → Type)
    (μ : Measure Ω) (E : PassageData Ω O W) (D : Ω → P02.Distance O),
    IsProbabilityMeasure μ → Nonempty O → Splicing E → E.PositiveUnits →
    (∀ᵐ ω ∂μ, P02.IsLocalLengthMetric (D ω) ∧ VanishingEdgeMesh E ω) →
    ∀ C : ℝ≥0, Upper μ E D C →
      0 ≤ S18.lowerOptimum (finiteLower μ E D) ∧
      S18.lowerOptimum (finiteLower μ E D) ≤ (C : ℝ≥0∞)

end CriticalFK.S17
