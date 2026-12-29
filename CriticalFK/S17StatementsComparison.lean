import CriticalFK.S17DefsExtraction

/-! All declarations below are proof targets, not assumed theorems. Each target
is a named proposition. Quantities and conventions are in the S17 definition files. -/
noncomputable section
open Set Filter MeasureTheory Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.S17

/-- U9.mesh, p.156: flag mesh controls face stars and primal edges, permits
topological tube following, and makes finitely many cut roundings negligible.
from: P8.5, D7.3, L7.4. No bound on the number of edges in a tube witness. -/
def U9_mesh : Prop :=
  (∀ (X : Type) [MetricSpace X] (n : ℕ+) (M : ST1.PlanarMap n)
    (φ : ST1.FlagSphere M.val ≃ₜ X) (m : ℝ), FlagMeshAt M φ m →
    (∀ f, ∀ x ∈ faceStar M φ f, ∀ y ∈ faceStar M φ f, dist x y ≤ 2 * m) ∧
    (∀ e, ∀ x ∈ primalEdgeImage M φ e, ∀ y ∈ primalEdgeImage M φ e,
      dist x y ≤ 2 * m)) ∧
  (∀ (X : Type) [MetricSpace X] (n : ℕ → ℕ+) (M : (j : ℕ) → ST1.PlanarMap (n j))
    (φ : (j : ℕ) → ST1.FlagSphere (M j).val ≃ₜ X) (m : ℕ → ℝ),
    (∀ j, FlagMeshAt (M j) (φ j) (m j)) → Tendsto m atTop (𝓝 0) →
    ∀ (γ : C(unitInterval, X)) (p : PortInstruction X), StrictlyFollows p γ →
      ∀ᶠ j in atTop, ∃ γ' : C(unitInterval, X),
        DrawsPrimal (M j) (φ j) γ' ∧ Follows p γ') ∧
  (∀ (X : Type) [MetricSpace X] (n : ℕ+) (M : ST1.PlanarMap n)
    (φ : ST1.FlagSphere M.val ≃ₜ X) (p q : C(unitInterval, X)),
    DrawsPrimal M φ p → DrawsPrimal M φ q → (range p ∩ range q).Nonempty →
    ∃ d : ST1.Dart n, primalVertexImage M φ d ∈ range p ∩ range q) ∧
  (∀ (T : ℕ → ℝ), (∀ j, 0 < T j) → Tendsto T atTop atTop → ∀ r : ℕ,
    Tendsto (fun j => (2 * (r : ℝ)) / T j) atTop (𝓝 0))

/-- D9.1, pp.156–157: the pathwise comparisons define completed-law measurable
events and are invariant under replacing the representative by an equivalent law.
Repair: measurability is a target, never inferred just from the word countable.
from: D7.3, L7.4, L2.10, P8.5. -/
def D9_1 : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] [StandardBorelSpace Ω] (O : Window)
    (W : ℕ → Type) (μ : Measure Ω), IsProbabilityMeasure μ →
    ∀ (E : PassageData Ω O W) (D : Ω → P02.Distance O),
    MeasurableReader E → Measurable D → E.PositiveUnits →
    (∀ᵐ ω ∂μ, P02.IsLocalLengthMetric (D ω)) →
    (∀ C : ℝ≥0, NullMeasurableSet {ω | UpperAt E (D ω) C ω} μ) ∧
    (∀ c : ℝ≥0, NullMeasurableSet {ω | LowerAt E (D ω) c ω} μ) ∧
    ∀ ν : Measure Ω, μ ≪ ν → ν ≪ μ →
      (∀ C, Upper μ E D C ↔ Upper ν E D C) ∧
      (∀ c, Lower μ E D c ↔ Lower ν E D c)

/-- U9.optima, p.157: finite deterministic optima retain weak comparisons;
an infinite lower optimum means every finite factor is admissible.
from: D9.1. ENNReal handles empty upper and unbounded lower sets. -/
def U9_optima : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (O : Window) (W : ℕ → Type)
    (μ : Measure Ω) (E : PassageData Ω O W) (D : Ω → P02.Distance O),
    (∀ C : ℝ≥0, S18.upperOptimum (finiteUpper μ E D) = C → Upper μ E D C) ∧
    (∀ c : ℝ≥0, S18.lowerOptimum (finiteLower μ E D) = c → Lower μ E D c) ∧
    (S18.lowerOptimum (finiteLower μ E D) = ∞ → ∀ c, Lower μ E D c)

/-- U9.intrinsic, p.157: a positive subpath lower comparison bounds internal
distance in every open enlargement of the compact protection, including the
bounded-denominator case. from: D9.1, L2.10, U9.mesh. -/
def U9_intrinsic : Prop :=
  ∀ (Ω : Type) (O : Window) (W : ℕ → Type) (E : PassageData Ω O W),
    E.PositiveUnits → OrderedWalkLaws E → ∀ (ω : Ω) (D : P02.Distance O),
    P02.IsLocalLengthMetric D → VanishingEdgeMesh E ω → ∀ c : ℝ≥0,
    0 < c → LowerAt E D c ω →
    ∀ (r : ℕ → ℕ) (w : (n : ℕ) → W (r n)) (K V : Set O) (x y : O),
    Protected E ω r w K x y → IsOpen V → K ⊆ V → ∀ B : ℝ≥0,
    (∀ᶠ n in atTop, E.cost ω (r n) (w n) ≤ B) →
    (c : ℝ≥0∞) * P02.internalDistance D V x y ≤
      liminf (fun n => E.cost ω (r n) (w n)) atTop

/-- U9.offset, p.157: the JOINT observation-law transport preserves both
optimal factors at every fixed backward/forward offset. This general transport
form takes precisely the full-data identity to be supplied by L7.21/T7.17;
field-marginal equivalence is insufficient. from: L7.21, T7.17, E7.2, L2.10,
P8.7, L8.8, D9.1. Raw edge costs stay unchanged. -/
def U9_offset : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (O : Window) (W : ℕ → Type)
    (μ : Measure Ω) (E : ℤ → PassageData Ω O W) (D : Ω → P02.Distance O)
    (ξ : ℝ), 0 < ξ → (E 0).PositiveUnits → JointUnitTransport μ E D ξ →
    ∀ i : ℤ,
      (∀ C, Upper μ (E i) D C ↔ Upper μ (E 0) D C) ∧
      (∀ c, Lower μ (E i) D c ↔ Lower μ (E 0) D c) ∧
      S18.upperOptimum (finiteUpper μ (E i) D) =
        S18.upperOptimum (finiteUpper μ (E 0) D) ∧
      S18.lowerOptimum (finiteLower μ (E i) D) =
        S18.lowerOptimum (finiteLower μ (E 0) D)

/-- E9.1, p.157: high winding quantiles satisfy both slack inequalities,
allowing atoms and infinite costs. General measure lemma, applied to the raw
winding laws after mesh proves eventual finiteness. Early finite maps (trees)
are excluded by the eventual quantifier. from: U9.mesh, D7.3, L7.21. -/
def E9_1 : Prop :=
  ∀ ν : ℕ → Measure ℝ≥0∞, (∀ j, IsProbabilityMeasure (ν j)) →
    (∀ j, ν j {0} = 0) → Tendsto (fun j => ν j (Iio ∞)) atTop (𝓝 1) →
    ∀ ε : ℝ, 0 < ε → ε < 1 / 4 →
    (∀ j, 0 < S18.A ν ε j) ∧ ∀ᶠ j in atTop,
      ENNReal.ofReal (1 - 2 * ε) ≤ ν j (Iic (ENNReal.ofReal (2 * S18.A ν ε j))) ∧
      ENNReal.ofReal (ε / 2) ≤ ν j (Ici (ENNReal.ofReal (S18.A ν ε j / 2)))

/-- U9.traversal, p.157: first/last crossing cuts charge a confined subwalk;
the rest of the original walk may escape. from: D7.3, U9.mesh. -/
def U9_traversal : Prop :=
  ∀ (Ω : Type) (O : Window) (W : ℕ → Type) (E : PassageData Ω O W),
    OrderedWalkLaws E → E.PositiveUnits →
    ∀ (ω : Ω) (j : ℕ) (g : S15.ShellGeometry) (s : S15.Shell),
    g.Valid → 0 < s.radius →
    EdgeMeshAt E ω j (g.clearance * s.radius / 2) → ∀ w : W j,
    E.available ω j w → dist (E.draw ω j w 0).1 s.center < g.inner * s.radius →
    g.outer * s.radius < dist (E.draw ω j w 1).1 s.center →
    ∃ a b : ℕ, a ≤ b ∧ b ≤ E.edges ω j w ∧
      Traverses g s (E.draw ω j (E.part j w a b)) ∧
      traversalCost E ω j g s ≤ (E.edges ω j (E.part j w a b) : ℝ≥0∞) ∧
      E.cost ω j (E.part j w a b) ≤ E.cost ω j w

end CriticalFK.S17
