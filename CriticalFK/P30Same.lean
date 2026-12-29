import CriticalFK.S15StatementsEL
import CriticalFK.S16StatementsConformal
import CriticalFK.S16StatementsRing
import CriticalFK.P30Clock
import CriticalFK.P30Conf

/-! P30: two final theorems, stated with the imports of `P30Statement`, so that the types agree
literally (other imports give other, equal, paths to the order and the topology). -/

noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped ENNReal Classical
namespace CriticalFK.P30
open CriticalFK.S15

/-- The series law for finitely many disjoint measurable bands. The curves of the families stay in
their bands except perhaps at the two ends. -/
theorem series_general (X : Type) [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (A : Measure X) (m : ℕ) (U : Fin m → Set X) (Δ : Fin m → Set (Curve X)) (Γ : Set (Curve X))
    (hU : ∀ i, MeasurableSet (U i)) (hd : ∀ i j, i ≠ j → Disjoint (U i) (U j))
    (hΔ : ∀ i, ∀ γ ∈ Δ i, ∀ t : Time, 0 < (t : ℝ) → (t : ℝ) < 1 → γ t ∈ U i)
    (hΓ : ∀ i, MandatorySubcrossing Γ (Δ i)) :
    ∑ i, extremalLength A (Δ i) ≤ extremalLength A Γ :=
  series_general' A m U Δ Γ hU hd hΔ hΓ

/-- Conformal invariance for a conformal bijection which is defined on an open set only. The curves
stay in the open sets except perhaps at their ends; nothing is said about the map on the boundary. -/
theorem conformal_on {U V : Set ℂ} {f : ℂ → ℂ} (hU : IsOpen U)
    (hf : DifferentiableOn ℂ f U) (hb : BijOn f U V) (Γ Δ : Set (Curve ℂ))
    (hΓ : ∀ γ ∈ Γ, ∀ t : Time, 0 < (t : ℝ) → (t : ℝ) < 1 → γ t ∈ U)
    (hΔ : ∀ γ ∈ Δ, ∀ t : Time, 0 < (t : ℝ) → (t : ℝ) < 1 → γ t ∈ V)
    (hΓΔ : ∀ γ ∈ Γ, ∃ η ∈ Δ, ∀ t : Time, 0 < (t : ℝ) → (t : ℝ) < 1 → η t = f (γ t))
    (hΔΓ : ∀ η ∈ Δ, ∃ γ ∈ Γ, ∀ t : Time, 0 < (t : ℝ) → (t : ℝ) < 1 → η t = f (γ t)) :
    extremalLength volume Δ = extremalLength volume Γ :=
  conformal_open hU hf hb Γ Δ hΓ hΔ hΓΔ hΔΓ

end CriticalFK.P30
