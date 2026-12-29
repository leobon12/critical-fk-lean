import CriticalFK.S18StatementsCapsRepair

noncomputable section
open Set MeasureTheory Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.S18

/-- U9.4c plateau repair, pp.164–165. Separating walls and transverse
markers are distinguished: lowering may overlap a marker but never the wall.
Compact plateaux have neighborhoods of exact constancy. Negative b is allowed.
from: finite smooth separation of compact sets; U9_4c access templates. -/
def U9_4c_plateaux : Prop :=
  ∀ (outer chamber wall marker core ambient : Set ℂ) (b H : ℝ),
    IsCompact outer → IsCompact chamber → IsCompact wall → IsCompact marker →
    IsCompact core → IsOpen ambient →
    outer ∪ chamber ∪ wall ∪ marker ∪ core ⊆ ambient →
    Disjoint outer chamber → Disjoint (wall ∪ marker) (outer ∪ chamber) →
    Disjoint core (outer ∪ chamber ∪ wall) →
    0 ≤ H → b ≤ H →
    ∃ g χ : ℂ → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) g ∧ ContDiff ℝ (⊤ : ℕ∞) χ ∧
      HasCompactSupport g ∧ HasCompactSupport χ ∧ tsupport g ⊆ ambient ∧
      Disjoint (tsupport g) outer ∧
      tsupport χ ⊆ ambient \ (outer ∪ chamber ∪ wall) ∧
      (∀ z, 0 ≤ χ z ∧ χ z ≤ 1) ∧
      (∃ V, IsOpen V ∧ chamber ⊆ V ∧ ∀ z ∈ V, g z = b) ∧
      (∃ V, IsOpen V ∧ wall ∪ marker ⊆ V ∧ ∀ z ∈ V, g z = H) ∧
      (∃ V, IsOpen V ∧ core ⊆ V ∧ ∀ z ∈ V, χ z = 1)

/-- U9.4d closure-net repair, p.166. Centers lie in the positivity set;
the compact encounter set is allowed to meet its boundary. This elementary
metric statement is intentionally general and needs no global χ minimum.
from: compactness and closure, followed by the local internal modulus. -/
def U9_4d_positive_centers : Prop :=
  ∀ {X : Type} [MetricSpace X] (positive encounters : Set X),
    IsCompact encounters → encounters ⊆ closure positive →
    ∀ ε : ℝ, 0 < ε → ∃ centers : Finset X,
      (∀ z ∈ centers, z ∈ positive) ∧
      ∀ x ∈ encounters, ∃ z ∈ centers, dist x z < ε

/-- U9.4e passage interface, pp.166–167. The actual selected modified
minimizer has an interval bracketed by two cheap terminal joins. This is the
geometric input to the separate 6C algebra, not an assumed theorem field.
from: E9.8, U9_4e_finite_itinerary, U9_4e_chamber, U9.4d, L9.4, L8.8. -/
def U9_4e_passage {Ω : Type} {O : Window} {W : ℕ → Type}
    (E : S17.PassageData Ω O W) (ω : Ω) (d' : P02.Distance O)
    (U disk : Set O) (q₀ q₁ : O) (γ : C(ℝ, O))
    (L B₀ a' u innerDistance e C c₁ : ℝ) : Prop :=
  ∃ s t : ℝ, 0 ≤ s ∧ s ≤ t ∧ t ≤ L ∧ t - s ≤ B₀ ∧
    innerDistance - 2 * e * u ≤ t - s ∧
    P02.internalDistance d' disk (γ s) q₀ ≤ ENNReal.ofReal (2 * e * u) ∧
    P02.internalDistance d' disk (γ t) q₁ ≤ ENNReal.ofReal (2 * e * u) ∧
    ENNReal.ofReal (a' * u / 2) ≤ volume (Icc s t ∩ γ ⁻¹' disk) ∧
    S17.F_U E ω U (γ s) (γ t) ≤ ENNReal.ofReal (c₁ * innerDistance + 4 * C * e * u)

end CriticalFK.S18
