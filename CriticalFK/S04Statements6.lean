import CriticalFK.S04Statements5Repair

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc
open scoped ENNReal Classical

namespace CriticalFK.S04

/-- L4.5 subcritical common-collar packet, pp.38–39. These are actual
jointly sampled representatives with local Gaussian-plus-continuous laws;
no independence of the charts or fields is imposed. Equality is as measures,
hence on every Borel subset of the common arc, on its specified side.
from: U4.3-approximation, U4.3-transport, U4.3-charge-factor (repaired). -/
def L4_5_boundary_subcritical : Prop :=
  ∀ γ : ℝ, Subcritical γ →
    ∀ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω), IsProbabilityMeasure P →
      ∀ (U V : Window) (I J : Set ℝ) (H : Ω → Fld U) (K : Ω → Fld V)
        (c : Ω → Collar U V I J),
        FlatEdge U J → Measurable H → Measurable K → MeasurableCollar c →
        LocGFFEdge U J (P.map H) → LocGFFEdge V I (P.map K) →
        (∀ᵐ ω ∂P, PullAdd (c ω).map (corr γ (c ω).map) (H ω) (K ω)) →
        ∀ᵐ ω ∂P,
          ENNReal.ofReal (boundaryScale γ) • boundaryInitial γ I (K ω) =
            boundaryPull (c ω)
              (ENNReal.ofReal (boundaryScale γ) • boundaryInitial γ J (H ω))

/-- L4.5 critical boundary packet, p.39. Both actual critical marginals
qualify, so their own fixed-field parameter limits are used.
from: U4.3-critical-covariance. -/
def L4_5_boundary_critical : Prop :=
  ∀ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω), IsProbabilityMeasure P →
    ∀ (U V : Window) (I J : Set ℝ) (H : Ω → Fld U) (K : Ω → Fld V)
      (c : Ω → Collar U V I J),
      FlatEdge U J → Measurable H → Measurable K → MeasurableCollar c →
      LocGFFEdge U J (P.map H) → LocGFFEdge V I (P.map K) →
      (∀ᵐ ω ∂P, PullAdd (c ω).map (fun z => 2*Real.log ‖deriv (c ω).map z‖) (H ω) (K ω)) →
      ∀ᵐ ω ∂P,
        ENNReal.ofReal boundaryScaleCritical • boundaryCritical V I (K ω) =
          boundaryPull (c ω) (ENNReal.ofReal boundaryScaleCritical • boundaryCritical U J (H ω))

/-- L4.5 bulk packet: an arbitrary common open conformal neighborhood;
no straight edge is required. Critical S01 versions are arbitrary given
local parameter limits, which is exactly the marginal-law qualification
stated by the paper. The inverse is restricted to the actual source.
from: U4.3-charge-factor (repaired), U4.3-critical-covariance, E2.1, L2.2. -/
def L4_5_bulk : Prop :=
  ∀ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω), IsProbabilityMeasure P →
    ∀ (U V : Window) (H : Ω → Fld U) (K : Ω → Fld V) (f : Ω → ℂ → ℂ),
      Measurable H → Measurable K →
      (∀ n : ℕ, Measurable (fun p : Ω × ℂ => iteratedDeriv n (f p.1) p.2)) →
      (∀ ω, Conf (f ω) V U) → LocGFF U (P.map H) → LocGFF V (P.map K) →
      (∀ γ : ℝ, Subcritical γ →
        (∀ᵐ ω ∂P, PullAdd (f ω) (corr γ (f ω)) (H ω) (K ω)) →
        ∀ᵐ ω ∂P, ∀ B : Set ℂ, MeasurableSet B → B ⊆ points V →
          qArea γ (K ω) B / ENNReal.ofReal (2 * gap γ) =
            qArea γ (H ω) (f ω '' B) / ENNReal.ofReal (2 * gap γ)) ∧
      ∀ (A : Fld U → Measure ℂ) (B : Fld V → Measure ℂ),
        BulkLimitFor U (P.map H) A → BulkLimitFor V (P.map K) B →
        (∀ᵐ ω ∂P, PullAdd (f ω) (fun z => 2*Real.log ‖deriv (f ω) z‖) (H ω) (K ω)) →
        ∀ᵐ ω ∂P, ∀ E : Set ℂ, MeasurableSet E → E ⊆ points V →
          B (K ω) E = A (H ω) (f ω '' E)

/-- L4.5, pp.38–39: boundary and bulk measures agree on actual common
neighborhoods; disk boundary measure has an intrinsic Borel equivariant
version. Prime ends remain distinct occurrences even if they land together.
from: U4.3-approximation, U4.3-transport, U4.3-charge-factor (repaired),
U4.3-critical-covariance, U4.3-intrinsic-version; the three packets above. -/
def L4_5 : Prop := L4_5_boundary_subcritical ∧ L4_5_boundary_critical ∧
  L4_5_bulk ∧ CriticalBulkCovariance ∧ U4_3_intrinsic_version

end CriticalFK.S04
