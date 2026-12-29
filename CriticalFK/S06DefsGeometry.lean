import CriticalFK.S06Defs
import CriticalFK.S04Defs

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology LQGMetric IGBlueprint MoT
open scoped ENNReal Classical
namespace CriticalFK.S06

/-- A property of an extended distance, not an assumed metric existence theorem. -/
def InteriorMetric (U : Set ℂ) (D : ℂ → ℂ → ℝ≥0∞) : Prop :=
  (∀ x ∈ U, D x x = 0) ∧
  (∀ x ∈ U, ∀ y ∈ U, D x y < ⊤ ∧ (D x y = 0 ↔ x = y)) ∧
  (∀ x ∈ U, ∀ y ∈ U, D x y = D y x) ∧
  (∀ x ∈ U, ∀ y ∈ U, ∀ z ∈ U, D x z ≤ D x y + D y z) ∧
  ContinuousOn (fun p : ℂ × ℂ => D p.1 p.2) (U ×ˢ U) ∧
  (∀ x ∈ U, ∀ ε > 0, ∃ δ > 0, ∀ y ∈ U, D x y < ENNReal.ofReal δ → dist x y < ε) ∧
  ∀ x ∈ U, ∀ y ∈ U, D x y =
    ⨅ (p : InteriorPath U) (_ : p.1 0 = x) (_ : p.1 1 = y), length D p.1 0 1

/-- A pseudo-distance on U only: nothing about finiteness, continuity or lengths. Distances
which are intrinsic in a larger domain (half plane, strip) have it on every box, while the
length clause of `InteriorMetric` fails on a box. -/
def PseudoMetricOn (U : Set ℂ) (D : ℂ → ℂ → ℝ≥0∞) : Prop :=
  (∀ x ∈ U, D x x = 0) ∧ (∀ x ∈ U, ∀ y ∈ U, D x y = D y x) ∧
  ∀ x ∈ U, ∀ y ∈ U, ∀ z ∈ U, D x z ≤ D x y + D y z

/-- Compact terminal sets, rather than individual points. -/
def setCost (D : ℂ → ℂ → ℝ≥0∞) (U A B : Set ℂ) : ℝ≥0∞ :=
  ⨅ (p : InteriorPath U) (_ : p.1 0 ∈ A) (_ : p.1 1 ∈ B), length D p.1 0 1

def Separates (p : ℝ → ℂ) (z : ℂ) (r : ℝ) : Prop :=
  ∀ q : C(ℝ, ℂ), q 0 = z → r < dist (q 1) z →
    ∃ t ∈ Icc (0 : ℝ) 1, q t ∈ p '' Icc 0 1

/-- A winding loop inside the annulus r<|w-z|<2r that separates z from radius 3r. -/
def windingCost (D : ℂ → ℂ → ℝ≥0∞) (z : ℂ) (r : ℝ) : ℝ≥0∞ :=
  ⨅ (p : InteriorPath {w | r < dist w z ∧ dist w z < 2 * r})
    (_ : p.1 0 = p.1 1) (_ : Separates p.1 z (3 * r)), length D p.1 0 1

/-- Finite common-root networks. A single construction works for all chosen boundary labels;
pairwise connectors then cost at most twice T. No boundary metric is defined. -/
def NetworkBound (U : Set ℂ) (D : ℂ → ℂ → ℝ≥0∞) (w : ℂ → ℝ≥0∞)
    (chart : ℂ → ℂ) (A : Set ℂ) (T : ℝ≥0∞) : Prop :=
  ∀ n : ℕ, ∀ a : Fin n → ℂ, (∀ i, a i ∈ A) → ∀ ε > 0,
    ∃ v : ℂ, v ∈ U ∧ ∃ p : Fin n → InteriorPath U,
      ∀ i, (p i).1 0 = v ∧ dist (chart ((p i).1 1)) (a i) < ε ∧
        weightedLength D w (p i).1 ≤ T + ENNReal.ofReal ε

/-- A measurable positive certificate below the raw, potentially nonmeasurable infimum. -/
def LowerCertificate {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (D : Ω → ℂ → ℂ → ℝ≥0∞) (U : Set ℂ) (ε : ℝ) (L : Ω → ℝ≥0∞) : Prop :=
  Measurable L ∧ ∀ᵐ ω ∂P, 0 < L ω ∧ L ω ≤ lowerCost U (D ω) ε

/-- Moment in [0,∞], so nonintegrability cannot silently turn the integral into zero. -/
def moment {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → ℝ≥0∞) (p : ℝ) : ℝ≥0∞ := ∫⁻ ω, X ω ^ p ∂P

example (U : Set ℂ) (D : ℂ → ℂ → ℝ≥0∞) (B : Set ℂ) :
    setCost D U ∅ B = ⊤ := by simp [setCost]
example {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) :
    moment P (fun _ => 0) 1 = 0 := by simp [moment]
example (U : Set ℂ) (D : ℂ → ℂ → ℝ≥0∞) (w : ℂ → ℝ≥0∞)
    (c : ℂ → ℂ) (A : Set ℂ) (T T' : ℝ≥0∞) (h : T ≤ T')
    (hn : NetworkBound U D w c A T) : NetworkBound U D w c A T' := by
  intro n a ha ε hε
  obtain ⟨v, hv, p, hp⟩ := hn n a ha ε hε
  exact ⟨v, hv, p, fun i => ⟨(hp i).1, (hp i).2.1,
    (hp i).2.2.trans (add_le_add h le_rfl)⟩⟩
end CriticalFK.S06
