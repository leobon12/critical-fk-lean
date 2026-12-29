import CriticalFK.S17DefsProfiles

noncomputable section
open Set Filter MeasureTheory Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.S17

/-- D9.1 closed-record construction obligation, pp.156–157. Cofinal equality
of the owner's regularized upper/lower arrays supplies ProfileSandwich. This
proposition then yields eventual realization on the fixed extraction, uniformly
over every protected endpoint/range test. from: D7.3, L7.4. -/
def D9_1_closed_records : Prop :=
  ∀ (Ω : Type) (O : Window) (W : ℕ → Type) (E : PassageData Ω O W) (ω : Ω),
    ProfileSandwich E ω → ClosedAttainability E ω

/-- D9.certificates realization obligation, p.160. Protected subsequential
budgets produce coherent finite-mark certificates on the original extraction
once the closed-attainability input is established. No minimizer over expanding
compact protections is inferred. from: D9_1_closed_records, D7.3, L7.4. -/
def D9_certificates_realization : Prop :=
  ∀ (Ω : Type) (O : Window) (W : ℕ → Type) (E : PassageData Ω O W),
    OrderedWalkLaws E → E.PositiveUnits → ∀ ω : Ω, ClosedAttainability E ω →
    ∀ (K : Set O) (x y : O) (t : ℝ≥0), IsCompact K → x ∈ K → y ∈ K →
    lowerProtectedBudget E ω K x y ≤ t → ProtectedCertificate E ω K x y t

end CriticalFK.S17
