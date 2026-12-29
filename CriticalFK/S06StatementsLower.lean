import CriticalFK.S06DefsCertificates

noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open scoped ENNReal Classical
namespace CriticalFK.S06
open CriticalFK.S04

/-- L4.9, pp.48–49, measurable positive-certificate step. The infimum is
represented only up to a null set under the specified disk law. Compact parent
perimeters are essential. from: D4_6_proxy_repaired, U4_6_costs,
L4.1, L4.4, positive exit costs, the deterministic boundary collar-covering lemma. -/
def U4_9_positive : Prop :=
  ∀ lo hi : ℝ, 0 < lo → lo ≤ hi → ∀ ε > 0,
    ∃ γ₀ ∈ Ioo gamma0 (2 : ℝ), ∀ γ ∈ Ioc γ₀ (2 : ℝ),
      ParentLowerVersion γ ε (fun s => parentLower γ s ε) ∧ ∀ s ∈ Icc lo hi,
      LowerCertificate (shapeLaw γ) (fun ω => unitProxy γ (diskField γ s ω))
        (points dWin) ε (parentLower γ s ε)

/-- L4.9, pp.48–49, uniform small-lower-tail step for the SAME representative.
The threshold is chosen after epsilon and the probability error; no inverse
moment bound or deterministic almost-sure cutoff is claimed.
from: U4_6_costs, L4.1, L4.4, interior/collar finite-cover dichotomy,
Fubini good-normal estimates and disjoint hit-centered Whitney crossings. -/
def U4_9_uniform : Prop :=
  ∀ lo hi : ℝ, 0 < lo → lo ≤ hi → ∀ ε > 0,
    ∃ γ₀ ∈ Ioo gamma0 (2 : ℝ), ∀ η > 0, ∃ ℓ > 0,
      ∀ γ ∈ Ioc γ₀ (2 : ℝ), ∀ s ∈ Icc lo hi,
        shapeLaw γ {ω | parentLower γ s ε ω < ENNReal.ofReal ℓ} < ENNReal.ofReal η
end CriticalFK.S06
