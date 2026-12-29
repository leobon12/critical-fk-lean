import CriticalFK.S06DefsLocal
import CriticalFK.S06StatementsProxy

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology LQGMetric IGBlueprint MoT
open scoped ENNReal Classical
namespace CriticalFK.S06

/-- D4.6-proxy, p.47: the normalized library metric at the fixed subcritical parameter
gamma0, and its local versions, exist; xi0 is its exponent and xi0 * Q0 < 1 (the only
use of the printed value 5/6). from: X-GM-metric, X-DFGPS, L02.exists_proxy_parameter,
local GFF comparison. -/
def D4_6_proxy_repaired : Prop :=
  NormalizedProxy proxy ∧ gamma0 ∈ Ioo (0 : ℝ) 2 ∧
  xiGamma gamma0 = xi0 ∧ LQGMetric.Q gamma0 = Q0 ∧ 0 < xi0 ∧ xi0 * Q0 < 1 ∧
  (∃ F, LocalVersion F) ∧ LocalVersion localProxy

/-- U4.6-pullback, pp.47–48: geometry-only countable maps, followed by random
standard-domain automorphisms, obey the charge-difference length rule.
The product law explicitly expresses independence BEFORE re-embedding.
The qualifying child marginal is essential; no independence after re-embedding.
from: D4_6_proxy_repaired, U4_6_versions_repaired, P4.6, L4.7, X-Devlin. -/
def U4_6_pullback_repaired : Prop :=
  ∀ {E Ω : Type} [MeasurableSpace E] [MeasurableSpace Ω]
    (ρ : Measure E) (P : Measure Ω) [IsProbabilityMeasure ρ] [IsProbabilityMeasure P]
    (U V : Window) (γ : ℝ) (h : Ω → Fld U)
    (f : ℕ → E → ℂ → ℂ) (a : ℕ → E × Ω → ℂ → ℂ)
    (g : ℕ → E × Ω → Fld V),
    Measurable h → MoT.Anc.LocGFF U (P.map h) →
    (∀ n e, Conf (f n e) V U) →
    (∀ n, ∀ᵐ ω ∂ρ.prod P, ConfOnto (a n ω) V V) →
    (∀ n, Measurable (g n) ∧ MoT.Anc.LocGFF V ((ρ.prod P).map (g n))) →
    (∀ n, ∀ᵐ ω ∂ρ.prod P, g n ω = chg γ V (f n ω.1 ∘ a n ω) (h ω.2)) →
    (∀ n z, Measurable (fun e => f n e z)) →
    (∀ n z, Measurable (fun ω => a n ω z)) →
    ∀ᵐ ω ∂ρ.prod P, ∀ n, ∀ p : InteriorPath (points V),
      length (localProxy U (h ω.2)) ((f n ω.1 ∘ a n ω) ∘ p.1) 0 1 =
        weightedLength (localProxy V (g n ω))
          (fun z => ENNReal.ofReal (‖deriv (f n ω.1 ∘ a n ω) z‖ ^ chargeWeight γ)) p.1

/-- U4.6-versions, p.48: arbitrary coupled qualifying marginals differing by a
continuous correction have the corresponding weighted path lengths. Fixed
source domains and one event for all compact paths; no universal null set over
couplings. from: D4_6_proxy_repaired, X-GM-metric, X-DFGPS Lemma 2.12, local confinement. -/
def U4_6_versions_repaired : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (U : Window) (h g : Ω → Fld U) (f : Ω → ℂ → ℝ),
    Measurable h → Measurable g →
    MoT.Anc.LocGFF U (P.map h) → MoT.Anc.LocGFF U (P.map g) →
    (∀ᵐ ω ∂P, ContinuousOn (f ω) (points U) ∧
      g ω = h ω + regular U (f ω)) →
    ∀ᵐ ω ∂P, ∀ p : InteriorPath (points U),
      length (localProxy U (g ω)) p.1 0 1 =
        weightedLength (localProxy U (h ω))
          (fun z => ENNReal.ofReal (Real.exp (xi0 * f ω z))) p.1

/-! The first texts of these three statements selected the version on each domain only from
restrictions of whole-plane fields; they are gone, and the old names mean the texts above. -/
def D4_6_proxy : Prop := D4_6_proxy_repaired
def U4_6_pullback : Prop := U4_6_pullback_repaired
def U4_6_versions : Prop := U4_6_versions_repaired
end CriticalFK.S06
