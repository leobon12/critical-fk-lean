import CriticalFK.S04Statements5
import CriticalFK.S04DefsChartInverse

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc
open scoped ENNReal Classical
namespace CriticalFK.S04

/-- U4.3-charge-factor, p.39, REPAIRED transcription: the bulk inverse
is taken in the source domain, not among arbitrary total-function values.
Boundary and bulk statements are simultaneous
in maps on one good-field event, with arbitrary continuous additions.
from: U4.3-transport, U4.3-approximation; MoT.S03A4 and Weyl multiplication. -/
def U4_3_charge_factor_repaired : Prop :=
  (∀ η ∈ Ioo (0:ℝ) 2, boundaryCharge η (Q η) = 0 ∧ bulkCharge η (Q η) = 0) ∧
  (∀ (U : Window) (J : Set ℝ), FlatEdge U J →
    ∀ P : Measure (Fld U), IsProbabilityMeasure P → LocGFFEdge U J P →
      ∀ η ∈ Ioo (0:ℝ) 2, ∀ᵐ h ∂P,
        ∀ (V : Window) (I : Set ℝ) (c : Collar U V I J) (q : ℝ) (u : ℂ → ℝ),
          ContinuousOn u (points V ∪ onLine I) →
          edgeLen η I (chargedField (V := V) q c.map u h) =
            (boundaryPull c (edgeLen η J h)).withDensity (fun x => ENNReal.ofReal
              (‖deriv c.map (x:ℂ)‖ ^ boundaryCharge η q * Real.exp (η*u (x:ℂ)/2)))) ∧
  ∀ U : Window, ∀ P : Measure (Fld U), IsProbabilityMeasure P → LocGFF U P →
    ∀ η ∈ Ioo (0:ℝ) 2, ∀ᵐ h ∂P,
      ∀ (V : Window) (f : ℂ → ℂ) (q : ℝ) (u : ℂ → ℝ),
        Conf f V U → ContinuousOn u (points V) →
        ∀ A : Set ℂ, MeasurableSet A → A ⊆ points V →
          qArea η (chargedField (V := V) q f u h) A =
            ∫⁻ w in f '' A, ENNReal.ofReal
              (‖deriv f (sourceInverse V f w)‖ ^ bulkCharge η q *
                Real.exp (η*u (sourceInverse V f w))) ∂qArea η h

/-- U4.3-critical-covariance / L4.5, p.39, concrete bulk packet. An
arbitrary field-dependent conformal neighborhood, with both marginal laws
qualifying; no limiting-variance or covariance theorem is assumed.
from: U4.3-charge-factor (repaired), E2.1, L2.2, U4.2-local-chaos. -/
def CriticalBulkCovariance : Prop :=
  ∀ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω), IsProbabilityMeasure P →
    ∀ (U V : Window) (H : Ω → Fld U) (K : Ω → Fld V) (f : Ω → ℂ → ℂ),
      Measurable H → Measurable K →
      (∀ n : ℕ, Measurable (fun p : Ω × ℂ => iteratedDeriv n (f p.1) p.2)) →
      (∀ ω, Conf (f ω) V U) → LocGFF U (P.map H) → LocGFF V (P.map K) →
      (∀ᵐ ω ∂P, PullAdd (f ω) (fun z => 2*Real.log ‖deriv (f ω) z‖) (H ω) (K ω)) →
      ∀ᵐ ω ∂P, ∀ E : Set ℂ, MeasurableSet E → E ⊆ points V →
        CriticalFK.S01.criticalChaos (K ω) E = CriticalFK.S01.criticalChaos (H ω) (f ω '' E)


end CriticalFK.S04
