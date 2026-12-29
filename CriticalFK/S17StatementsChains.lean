import CriticalFK.S17DefsExtraction

noncomputable section
open Set Filter MeasureTheory Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.S17

/-- U9.upper-chain, p.158: chronological circuit containment surgery produces
a finite occurrence ledger and the displayed cost bound, including terminal
weight error. The ledger is a CONCLUSION, not a sum inequality assumed up front.
from: P8.1, L2.10, U9.mesh, D9.1; accounting: F11.upper_chain_bound. -/
def U9_upper_chain : Prop :=
  ∃ cgeom : ℝ, 0 < cgeom ∧
  ∀ (Ω : Type) (O : Window) (W : ℕ → Type) (E : PassageData Ω O W),
    Splicing E → E.PositiveUnits → ∀ (ω : Ω) (D : P02.Distance O),
    P02.IsLocalLengthMetric D → VanishingEdgeMesh E ω →
    ∀ (g : S15.ShellGeometry) (K : Set O) (S : ℕ → Finset S15.Shell)
      (r : ℕ → ℝ) (a K₀ ξ : ℝ),
    g.Valid → IsCompact K → 0 < a → 0 < K₀ → 0 < ξ →
    Tendsto r atTop (𝓝 0) → Tendsto (fun N => terminalWeight ξ (S N)) atTop (𝓝 0) →
    (∀ N, UpperCover E ω D g K (S N) (r N) a K₀ ξ) →
    ∀ (γ : C(unitInterval, O)) (p : PortInstruction O), range γ ⊆ K →
    (∃ s t, γ s ≠ γ t) → P02.curveLength D γ < ∞ → StrictlyFollows p γ →
    ∀ᶠ N in atTop, ∃ L : ChainLedger, UpperLedger D γ (S N) L a ξ ∧
      ∀ η : ℝ, 0 < η → ∀ᶠ j in atTop, ∃ w : W j,
        E.available ω j w ∧ Follows p (E.draw ω j w) ∧
        E.cost ω j w ≤ ENNReal.ofReal
          (K₀ * L.weightSum ξ + cgeom * K₀ * terminalWeight ξ (S N) + η) ∧
        E.cost ω j w ≤ ENNReal.ofReal (K₀ / a) * P02.curveLength D γ +
          ENNReal.ofReal (cgeom * K₀ * terminalWeight ξ (S N) + η)

/-- U9.small-circuits, pp.158–160: all-point successful covers give arbitrarily
small simple surrounding circuits, with a fixed positive hole at each chosen
shell. The full-measure event is not allowed to depend on the point.
from: P8.1, U9.mesh. -/
def U9_small_circuits : Prop :=
  ∀ (Ω : Type) (O : Window) (W : ℕ → Type) (E : PassageData Ω O W)
    (ω : Ω) (D : P02.Distance O) (g : S15.ShellGeometry) (a K₀ ξ : ℝ),
    g.Valid → 0 < K₀ → 0 < ξ →
    (∀ K : Set O, IsCompact K →
      ∃ (S : ℕ → Finset S15.Shell) (r : ℕ → ℝ),
        Tendsto r atTop (𝓝 0) ∧
        Tendsto (fun N => terminalWeight ξ (S N)) atTop (𝓝 0) ∧
        ∀ N, UpperCover E ω D g K (S N) (r N) a K₀ ξ) → SmallCircuitsAt E ω

/-- U9.lower-chain, pp.158–159: whole-edge disjoint charges give a reference
circle chain with a separate vanishing endpoint-continuity error. No shell
interior-diameter bound in w_i units is assumed. Positive k controls the number
of complete marked portions at each fixed mesh.
from: P8.1, L2.10, U9.traversal, D7.3; accounting: F11.lower_chain_bound. -/
def U9_lower_chain : Prop :=
  ∀ (Ω : Type) (O : Window) (W : ℕ → Type) (E : PassageData Ω O W),
    Splicing E → E.PositiveUnits → ∀ (ω : Ω) (D : P02.Distance O),
    P02.IsLocalLengthMetric D → VanishingEdgeMesh E ω →
    ∀ (g : S15.ShellGeometry) (K : Set O) (S : ℕ → Finset S15.Shell)
      (r : ℕ → ℝ) (b k ξ : ℝ),
    g.Valid → g.outer + 2 * g.clearance < g.enlargement →
    0 < b → 0 < k → 0 < ξ →
    Tendsto r atTop (𝓝 0) → Tendsto (fun N => terminalWeight ξ (S N)) atTop (𝓝 0) →
    (∀ N, LowerCover E ω D g K (S N) (r N) b k ξ) →
    ∀ (u : ℕ → ℕ) (w : (j : ℕ) → W (u j)) (x y : O) (B : ℝ≥0),
    Protected E ω u w K x y → (∀ᶠ j in atTop, E.cost ω (u j) (w j) ≤ B) →
    ∃ (L : ℕ → ChainLedger) (e : ℕ → ℝ), Tendsto e atTop (𝓝 0) ∧
      (∀ N, (L N).Ordered ∧ (∀ i, (L N).shell i ∈ S N) ∧
        D (x, y) ≤ ENNReal.ofReal (b * (L N).weightSum ξ + e N) ∧
        ENNReal.ofReal (k * (L N).weightSum ξ) ≤
          liminf (fun j => E.cost ω (u j) (w j)) atTop ∧
        (∀ m : ℝ, 0 < m → (∀ s ∈ S N, m ≤ S18.weight ξ s.label) →
          ((L N).count : ℝ) ≤ (B : ℝ) / (k * m))) ∧
      ENNReal.ofReal (k / b) * D (x, y) ≤ liminf (fun j => E.cost ω (u j) (w j)) atTop

/-- L9.2 upper part, pp.158–159. Probability tolerance and reference cutoffs are
fixed before K and the label set. High-probability covers are the upstream P8.1
input, not an assumed comparison. from: P8.1, U9.uniform, U9.upper-chain,
U9.small-circuits. -/
def L9_2_upper : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (O : Window) (W : ℕ → Type)
    (μ : Measure Ω) (E : PassageData Ω O W) (D : Ω → P02.Distance O)
    (g : S15.ShellGeometry) (up low : ℝ → ℤ → Set Ω) (ξ α q a b : ℝ),
    IsProbabilityMeasure μ → Measurable D → Splicing E → E.PositiveUnits →
    g.Valid → 0 < ξ → 0 < α → α ≤ 1 → 0 < q → q < 1 → 0 < a → 0 < b →
    (∀ᵐ ω ∂μ, P02.IsLocalLengthMetric (D ω) ∧ VanishingEdgeMesh E ω) →
    ShellTransfer μ E D g up low ξ α q a b →
    ∀ (I : Set ℕ) (G : ℕ → Finset ℤ) (K₀ : ℝ),
    (∀ J, ∃ N ∈ I, J ≤ N) → 0 < K₀ →
    (∀ N ∈ I, HighLabels μ (up K₀) α q N (G N)) →
      Upper μ E D (Real.toNNReal (K₀ / a)) ∧ ∀ᵐ ω ∂μ, SmallCircuitsAt E ω

/-- L9.2 lower part, pp.158–159. Its label set may differ from the upper set.
from: P8.1, U9.uniform, U9.lower-chain, U9.traversal. -/
def L9_2_lower : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (O : Window) (W : ℕ → Type)
    (μ : Measure Ω) (E : PassageData Ω O W) (D : Ω → P02.Distance O)
    (g : S15.ShellGeometry) (up low : ℝ → ℤ → Set Ω) (ξ α q a b : ℝ),
    IsProbabilityMeasure μ → Measurable D → Splicing E → E.PositiveUnits →
    g.Valid → g.outer + 2 * g.clearance < g.enlargement →
    0 < ξ → 0 < α → α ≤ 1 → 0 < q → q < 1 → 0 < a → 0 < b →
    (∀ᵐ ω ∂μ, P02.IsLocalLengthMetric (D ω) ∧ VanishingEdgeMesh E ω) →
    ShellTransfer μ E D g up low ξ α q a b →
    ∀ (I : Set ℕ) (G : ℕ → Finset ℤ) (k : ℝ),
    (∀ J, ∃ N ∈ I, J ≤ N) → 0 < k →
    (∀ N ∈ I, HighLabels μ (low k) α q N (G N)) →
      Lower μ E D (Real.toNNReal (k / b))

/-- L9.2 infinite-factor assertion. This universal assertion also keeps the
distinct-endpoint condition that is essential when the lower optimum is infinite.
from: L9.2 lower part, F11.infinite_lower_comparison. -/
def L9_2_infinite : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (O : Window) (W : ℕ → Type)
    (μ : Measure Ω) (E : PassageData Ω O W) (D : Ω → P02.Distance O),
    (∀ᵐ ω ∂μ, P02.IsLocalLengthMetric (D ω)) →
    (∀ c : ℝ≥0, Lower μ E D c) → ∀ᵐ ω ∂μ,
      ∀ (r : ℕ → ℕ) (w : (n : ℕ) → W (r n)) (K : Set O) (x y : O),
        Protected E ω r w K x y → x ≠ y →
        Tendsto (fun n => E.cost ω (r n) (w n)) atTop (𝓝 ∞)

/-- L9.2 diverging shell factors. The threshold may vary with N and tends to
infinity along the unbounded label intervals. Monotonicity is the literal
inclusion of lower-threshold events for an arbitrary supplied test family.
from: L9_2_lower, U9.uniform, U9.lower-chain. -/
def L9_2_diverging : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (O : Window) (W : ℕ → Type)
    (μ : Measure Ω) (E : PassageData Ω O W) (D : Ω → P02.Distance O)
    (g : S15.ShellGeometry) (up low : ℝ → ℤ → Set Ω) (ξ α q a b : ℝ),
    IsProbabilityMeasure μ → Measurable D → Splicing E → E.PositiveUnits →
    g.Valid → g.outer + 2 * g.clearance < g.enlargement →
    0 < ξ → 0 < α → α ≤ 1 → 0 < q → q < 1 → 0 < a → 0 < b →
    (∀ᵐ ω ∂μ, P02.IsLocalLengthMetric (D ω) ∧ VanishingEdgeMesh E ω) →
    ShellTransfer μ E D g up low ξ α q a b →
    (∀ k l : ℝ, k ≤ l → ∀ i, low l i ⊆ low k i) →
    ∀ (I : Set ℕ) (G : ℕ → Finset ℤ) (k : ℕ → ℝ),
    (∀ J, ∃ N ∈ I, J ≤ N) →
    Tendsto k (atTop ⊓ Filter.principal I) atTop →
    (∀ N ∈ I, HighLabels μ (low (k N)) α q N (G N)) →
      ∀ c : ℝ≥0, Lower μ E D c

/-- L9.2, pp.158–159: both independent covers, diverging factors, and the
positive-advance consequence. from: L9_2_upper, L9_2_lower,
L9_2_diverging, L9_2_infinite. -/
def L9_2 : Prop := L9_2_upper ∧ L9_2_lower ∧ L9_2_diverging ∧ L9_2_infinite

end CriticalFK.S17
