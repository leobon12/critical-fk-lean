import CriticalFK.S18DefsData
import Mathlib.Order.LiminfLimsup

noncomputable section
open Set Filter MeasureTheory Topology IGBlueprint
open scoped ENNReal NNReal
namespace CriticalFK.S18

/-- Readouts supplied by the owners of the prototype and its extractions.
E indexes actual joint extractions; no extraction axiom is a field here. -/
structure QuantileInput (E Ω : Type) [MeasurableSpace Ω] (O : Window)
    (W : ℕ → Type) where
  winding : ℕ → Measure ℝ≥0∞
  traversal : ℕ → Measure ℝ≥0∞
  εU : ℝ
  εL : ℝ
  ξ : ℝ
  comparison : E → ComparisonInput Ω O W
  index : E → ℕ → ℕ

def QuantileInput.a {E Ω O W} [MeasurableSpace Ω] (q : QuantileInput E Ω O W) :
    ℕ → ℝ := A q.winding q.εU

def QuantileInput.ratio {E Ω O W} [MeasurableSpace Ω]
    (q : QuantileInput E Ω O W) (e : E) (r : ℤ) : ℕ → ℝ :=
  offsetRatio q.a (q.index e) ((q.comparison e).passage 0).denominator q.ξ r

/-- Eventual three-test bootstrap. The lower threshold has both budget and
probability slack; τ is the owner's narrower-band traversal-cost law. -/
def ScaleTest (a : ℕ → ℝ) (τ : ℕ → Measure ℝ≥0∞)
    (ε σ M d slack : ℝ) (m j : ℕ) : Prop :=
  m ≤ j ∧ 1 ≤ j ∧ M⁻¹ < a j / a (j - 1) ∧ a j / a (j - 1) < M ∧
  a (j - m) / a j < (2 : ℝ) ^ (-σ * m) ∧
  ENNReal.ofReal (1 - ε + slack) ≤
    τ j (Ici (ENNReal.ofReal ((1 + slack) * d * a j)))

/-- All backward limits of increasingly long successful runs. The convergence
is part of set membership, not an assumed existence theorem. -/
def BackwardLimits (a : ℕ → ℝ) (ξ : ℝ) (passes : ℕ → Prop) : Set (ℕ → ℝ) :=
  {r | ∃ j : ℕ → ℕ, Tendsto j atTop atTop ∧
    (∀ i : ℕ, ∀ᶠ k in atTop, i ≤ j k ∧ passes (j k - i)) ∧
    ∀ i : ℕ, Tendsto (fun k => a (j k - i) / (a (j k) * weight ξ i))
      atTop (𝓝 (r i))}

def PowerGrowth (a : ℕ → ℝ) (ξ : ℝ) : Prop :=
  ∀ σ : ℝ, 0 < σ → σ < ξ → ∃ K : ℝ, 0 < K ∧
    ∀ P' P : ℝ, 1 ≤ P' → P' ≤ P → scale a P' / scale a P ≤ K * (P' / P) ^ σ

theorem QuantileInput.a_pos {E Ω O W} [MeasurableSpace Ω]
    (q : QuantileInput E Ω O W) (j : ℕ) : 0 < q.a j := A_pos ..

theorem scaleTest_index (a : ℕ → ℝ) (τ : ℕ → Measure ℝ≥0∞)
    (ε σ M d slack : ℝ) (m j : ℕ)
    (h : ScaleTest a τ ε σ M d slack m j) : m ≤ j ∧ 1 ≤ j := ⟨h.1, h.2.1⟩

theorem powerGrowth_at_one (a : ℕ → ℝ) (ξ σ : ℝ)
    (h : PowerGrowth a ξ) (hσ : 0 < σ) (hξ : σ < ξ) :
    ∃ K : ℝ, 0 < K ∧ ∀ P : ℝ, 1 ≤ P → a 0 / scale a P ≤ K * (1 / P) ^ σ := by
  obtain ⟨K, hK, hbound⟩ := h σ hσ hξ
  exact ⟨K, hK, fun P hP => by simpa [scale_one] using hbound 1 P le_rfl hP⟩

end CriticalFK.S18
