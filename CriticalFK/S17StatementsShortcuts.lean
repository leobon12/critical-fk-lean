import CriticalFK.S17DefsShortcuts

noncomputable section
open Set Filter MeasureTheory Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.S17

/-- U9.rectangle-cut, p.161: first square exit and last parallel-midline crossing
select the half-square, with fixed tie order. A fixed positive width and compact
center range give a positive reference separation cutoff in probability.
Repair: no uniform bound is asserted for widths tending to zero.
from: U9.mesh, D7.3, D9.certificates, L2.10. -/
def U9_rectangle_cut : Prop :=
  (∀ (γ : C(unitInterval, ℂ)) (d : ℝ), 0 < d → d ≤ squareAdvance (γ 0) (γ 1) →
    let R := cutRectangle γ d
    let a := lastMidline γ d
    let b := firstSquareExit γ d
    a < b ∧ R.center = γ 0 ∧ R.width = d ∧
      γ a ∈ R.face false ∧ γ b ∈ R.face true ∧ γ '' Icc a b ⊆ R.carrier ∧
      ∀ t < b, squareAdvance (γ 0) (γ t) < d) ∧
  (∀ (Ω : Type) [MeasurableSpace Ω] (O : Window) (μ : Measure Ω)
    (D : Ω → P02.Distance O) (M U : Set O) (d δ η : ℝ),
    IsProbabilityMeasure μ → Measurable D →
    (∀ᵐ ω ∂μ, P02.IsLocalLengthMetric (D ω)) →
    IsCompact M → IsOpen U → M ⊆ U → 0 < d → 0 < δ → 0 < η →
    ∃ a : ℝ, 0 < a ∧ ENNReal.ofReal (1 - η) ≤ μ {ω |
      ∀ R : HalfRectangle, PermittedRectangle M U d δ R →
      ∀ x y : O, x.1 ∈ R.face false → y.1 ∈ R.face true →
        ENNReal.ofReal a ≤ D ω (x, y) ∧
        D ω (x, y) ≤ P02.internalDistance (D ω) U x y})

/-- The measurable rectangle event required by L9.5. The quantifier over the
compact continuous family of centers and all certificate records is retained.
from: D9.certificates, U9.rectangle-cut, L2.10. -/
def shortcut_event_measurable : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] [StandardBorelSpace Ω] (O : Window)
    (W : ℕ → Type) (μ : Measure Ω) (E : PassageData Ω O W)
    (D : Ω → P02.Distance O) (M U : Set O) (d δ : ℝ) (c₁ : ℝ≥0),
    IsProbabilityMeasure μ → MeasurableReader E → Measurable D →
    (∀ᵐ ω ∂μ, P02.IsLocalLengthMetric (D ω)) →
    IsCompact M → IsOpen U → M ⊆ U → 0 < d → 0 < δ →
      NullMeasurableSet (ShortcutEvent E D M U d δ c₁) μ

/-- U9.shortcut-charge, p.161: absence of all c₁ shortcuts forces a c₂ charge,
where c<c₂<c₁. Sum only after the new positive charge bounds the number of
marked portions. The same sum of shell weights controls the reference chain.
This includes c=0. from: U9.rectangle-cut, U9.optima, U9.lower-chain,
D9.1, D9.certificates. -/
def U9_shortcut_charge : Prop :=
  ∀ (Ω : Type) (O : Window) (W : ℕ → Type) (E : PassageData Ω O W),
    Splicing E → E.PositiveUnits → E.DivergingUnits →
    ∀ (ω : Ω) (D : P02.Distance O) (g : S15.ShellGeometry),
    P02.IsLocalLengthMetric D → VanishingEdgeMesh E ω → ClosedAttainability E ω →
    g.Valid → g.outer + 2 * g.clearance < g.enlargement →
    ∀ (K : Set O) (S : ℕ → Finset S15.Shell) (r : ℕ → ℝ)
      (d δ a b ξ δ₁ : ℝ) (c c₂ c₁ : ℝ≥0),
    0 < d → 0 < δ → d + δ < (g.outer - g.inner) / 100 →
    0 < a → 0 < b → 0 < ξ → c < c₂ → c₂ < c₁ →
    0 < δ₁ → δ₁ < ((c₂ : ℝ) - c) * a → LowerAt E D c ω →
    Tendsto r atTop (𝓝 0) → Tendsto (fun N => terminalWeight ξ (S N)) atTop (𝓝 0) →
    (∀ N, AbsenceCover E ω D g K (S N) (r N) d δ a b ξ c₁) →
    ∀ (u : ℕ → ℕ) (w : (j : ℕ) → W (u j)) (x y : O) (B : ℝ≥0),
    Protected E ω u w K x y → (∀ᶠ j in atTop, E.cost ω (u j) (w j) ≤ B) →
    ∃ (L : ℕ → ChainLedger) (e e' : ℕ → ℝ),
      Tendsto e atTop (𝓝 0) ∧ Tendsto e' atTop (𝓝 0) ∧
      (∀ N, (L N).Ordered ∧ (∀ i, (L N).shell i ∈ S N) ∧
        (c : ℝ≥0∞) * D (x, y) + ENNReal.ofReal (δ₁ * (L N).weightSum ξ) ≤
          liminf (fun j => E.cost ω (u j) (w j)) atTop + ENNReal.ofReal (e N) ∧
        D (x, y) ≤ ENNReal.ofReal (b * (L N).weightSum ξ + e' N) ∧
        (∀ m : ℝ, 0 < m → (∀ s ∈ S N, m ≤ S18.weight ξ s.label) →
          ((L N).count : ℝ) ≤ (B : ℝ) / ((c₂ : ℝ) * a * m))) ∧
      ENNReal.ofReal ((c : ℝ) + δ₁ / b) * D (x, y) ≤
        liminf (fun j => E.cost ω (u j) (w j)) atTop

/-- L9.5, pp.160–161: a strict optimal-factor gap supplies positive-probability
fixed-width rectangle shortcuts on at least HALF the N+1 labels in [N,2N].
The constants depend on the fixed gap and geometry, and are chosen before all
later near-saturation tolerances. No independence between label events is used.
from: U9.factor-order, U9.offset, U9.uniform, P8.1, U9.rectangle-cut,
U9.shortcut-charge, U9.lower-chain, D9.certificates. -/
def L9_5_density : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] [StandardBorelSpace Ω] (O : Window)
    (W : ℕ → Type) (μ : Measure Ω) (E : ℤ → PassageData Ω O W)
    (D : Ω → P02.Distance O) (g : S15.ShellGeometry) (s : S15.Shell)
    (ξ q a b : ℝ),
    0 < ξ → 0 < q → q < 1 / 8 → 0 < a → 0 < b →
    ExtractionInput μ E D g s ξ (1 / 10) q a b → (E 0).DivergingUnits →
    ShortcutTransfer μ E D g s ξ (1 / 10) →
    ∀ c C c₁ : ℝ≥0,
    S18.lowerOptimum (finiteLower μ (E 0) D) = c →
    S18.upperOptimum (finiteUpper μ (E 0) D) = C → c < c₁ → c₁ < C →
    ∃ d δ p : ℝ, 0 < d ∧ 0 < δ ∧ d + δ < (g.outer - g.inner) / 100 ∧
      0 < p ∧ p < 1 ∧ ∀ᶠ N in atTop,
        ShortcutDensity μ E D g s d δ c₁ p (1 / 2) 0 N

/-- U9.shift, pp.160–161: a fixed integer shift loses only boundedly many
labels and converts w_(i+m)=w_i*w_m. The statement stays general for arbitrary
good-label sets. It gives no assertion for m depending on N.
from: L9.5, U9.offset. -/
def U9_shift : Prop :=
  (∀ A : Set ℤ,
    (∀ᶠ N : ℕ in atTop, ((N : ℝ) + 1) / 2 ≤
      (((Finset.Icc (N : ℤ) (2 * N)).filter (fun i => i ∈ A)).card : ℝ)) →
    ∀ (m : ℤ) (α : ℝ), 0 < α → α < 1 / 2 → ∀ᶠ N : ℕ in atTop,
      α * ((N : ℝ) + 1) ≤
        (((Finset.Icc (N : ℤ) (2 * N)).filter (fun i => i + m ∈ A)).card : ℝ)) ∧
  (∀ (ξ : ℝ) (i m : ℤ), S18.weight ξ (i + m) = S18.weight ξ i * S18.weight ξ m)

/-- L9.5, pp.160–161, full printed conclusion including fixed shifts.
from: L9_5_density, U9.shift. -/
def L9_5 : Prop := L9_5_density ∧ U9_shift

end CriticalFK.S17
