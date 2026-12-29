import CriticalFK.S06DefsGeometry

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology LQGMetric IGBlueprint MoT
open scoped ENNReal Classical
namespace CriticalFK.S06

/-- U4.6-costs, p.47: set-to-set costs and forced-intersection winding costs
have every required normalized moment, uniformly in center and scale.
Connected ambient domain is the repair to the printed DFGPS statement.
from: D4_6_proxy_repaired, X-DFGPS, deterministic planar crossing construction. -/
def U4_6_costs : Prop :=
  ∀ U A B : Set ℂ, IsOpen U → IsConnected U → IsCompact A → IsCompact B →
    IsConnected A → IsConnected B → A ⊆ U → B ⊆ U → Disjoint A B →
    ¬ A.Subsingleton → ¬ B.Subsingleton → ∀ p > 0, ∃ C : ℝ, 0 < C ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (h : Ω → DistC), IsNormalizedWPGFF h P → ∀ z : ℂ, ∀ r > 0,
      let N := fun ω => ENNReal.ofReal
        (r ^ (xi0 * Q0) * Real.exp (xi0 * circleAvg (h ω) r z))
      let A' := (fun w : ℂ => (r : ℂ) * w + z) '' A
      let B' := (fun w : ℂ => (r : ℂ) * w + z) '' B
      let U' := (fun w : ℂ => (r : ℂ) * w + z) '' U
      let X := fun ω => setCost (fun u v => ENNReal.ofReal ((proxy (h ω)).1 (u,v)))
        U' A' B' / N ω
      let W := fun ω => windingCost
        (fun u v => ENNReal.ofReal ((proxy (h ω)).1 (u,v))) z r / N ω
      AEMeasurable X P ∧ AEMeasurable W P ∧
      moment P X p ≤ ENNReal.ofReal C ∧ moment P X (-p) ≤ ENNReal.ofReal C ∧
      moment P W p ≤ ENNReal.ofReal C

/-- U4.6-weight, p.47: Cauchy's estimate controls the TOTAL map into the disk,
with one universal constant. from: complex Cauchy derivative estimate. -/
def U4_6_weight : Prop :=
  ∀ γ ∈ Ioc gamma0 (2 : ℝ), ∀ F : ℂ → ℂ,
    DifferentiableOn ℂ F (points quantumStrip) →
    MapsTo F (points quantumStrip) (Metric.ball 0 1) →
    (∀ z ∈ points quantumStrip, ‖deriv F z‖ ≤ 2 / stripRadius z) ∧
    (∀ z ∈ points quantumStrip,
      ENNReal.ofReal (‖deriv F z‖ ^ chargeWeight γ) ≤ upperWeight γ z)
end CriticalFK.S06
