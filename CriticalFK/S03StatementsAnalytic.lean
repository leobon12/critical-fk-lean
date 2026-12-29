import CriticalFK.S03DefsAnalytic
import CriticalFK.S03StatementsLeading

noncomputable section
open Real MeasureTheory Filter Set
open scoped Topology ENNReal
namespace CriticalFK.S03

/-- U3.criticalDisk, p.29. Finiteness, positivity and the critical perimeter
coefficient, with uniform two-sided bounds after absorbing small perimeters.
from: U3_disk, U3_units, X-DSHPW. -/
def U3_criticalDisk : Prop :=
  (∀ p : ℕ, 0 < diskPartition p X ∧ diskPartition p X ≠ ⊤ ∧ 0 < f p) ∧
  Tendsto (fun p : ℕ => π^2*(p:ℝ)^2*f p/(8*log p)) atTop (𝓝 1) ∧
  (∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∀ p : ℕ,
    C₁*log (p+2)/(p+1:ℝ)^2 ≤ f p ∧ f p ≤ C₂*log (p+2)/(p+1:ℝ)^2) ∧
  (∃ C : ℝ, ∀ p, f p ≤ C)

/-- U3.resolvent, p.29. The selected cut exists, has the exact disk moments
and solves the symmetric principal-value equation. Repair G2: local C¹
regularity and endpoint continuity are conclusions, not assumed inputs.
from: U3_criticalDisk, U3_gasketWeights, X-BBG. -/
def U3_resolvent : Prop := ∀ x : ℝ, 0 < x → x < X →
  IsResolvent x (spectralCut x)

/-- U3.hilbertSetup, p.30. Change of variable with the correct symmetric PV
and weighted normalization. from: U3_resolvent. -/
def U3_hilbertSetup : Prop := ∀ x : ℝ, 0 < x → x < X →
  HilbertData (A x) (betaSq x) (c x) (r x) ∧
  F03.densityMass (A x) (betaSq x) (r x) = 1 ∧
  (∀ t ∈ Ioo (A x) (betaSq x), 0 < r x t) ∧
  ∀ p : ℕ, F p x = ∫ t in A x..betaSq x,
    (c x - sqrt t)^p * r x t / (2*sqrt t)

/-- E3.4, p.30. GENERAL finite Hilbert inversion: the arcsine expectation and
its mean are conclusions for arbitrary regular Hilbert data. Endpoints are
included by continuity. Repair G2 is the explicit local regularity condition.
from: U3_hilbertSetup for the application; X-Plemelj for this general lemma. -/
def E3_4 : Prop := ∀ a b q : ℝ, ∀ R : ℝ → ℝ, HilbertData a b q R →
  F03.moment a b 1 = q ∧ ∀ t ∈ Icc a b, R t = F03.inversionDensity a b t

/-- U3.endpoint, p.30. Normalization (also for arbitrary Hilbert data), actual
endpoint limits, critical moment extension and a uniform negative-endpoint gap.
from: E3_4, U3_units, U3_criticalDisk. -/
def U3_endpoint : Prop :=
  (∀ a b q : ℝ, ∀ R : ℝ → ℝ, HilbertData a b q R → F03.densityMass a b R = 1 →
    q^2-a*b*F03.moment a b (-1)^2 = 8) ∧
  (∀ x : ℝ, 0 < x → x < X →
    c x^2-A x*betaSq x*F03.moment (A x) (betaSq x) (-1)^2 = 8 ∧
    F03.moment (A x) (betaSq x) 2 = (A x+betaSq x)/2) ∧
  Tendsto (fun x => alpha x (spectralCut x)) (𝓝[<] X) (𝓝 0) ∧
  Tendsto (fun x => beta x (spectralCut x)) (𝓝[<] X) (𝓝 (π*cStar/2)) ∧
  Tendsto (fun x => (spectralCut x).right) (𝓝[<] X) (𝓝 cStar) ∧
  Tendsto (fun x => (spectralCut x).left) (𝓝[<] X) (𝓝 (cStar*(1-π/2))) ∧
  (∃ eps x₀ : ℝ, 0 < eps ∧ 0 < x₀ ∧ x₀ < X ∧
    ∀ x ∈ Ioo x₀ X, |(spectralCut x).left| ≤ (1-eps)*cStar) ∧
  (∀ p : ℕ, F p X = F03.diskMoment 0 ((π*cStar/2)^2) cStar p) ∧
  |cStar*(1-π/2)| < cStar

/-- L3.3, p.30. Hilbert inversion, normalization and limiting endpoints.
from: E3_4, U3_endpoint. -/
def L3_3 : Prop := E3_4 ∧ U3_endpoint

/-- E3.5, p.30. Elliptic endpoint equations in the actual spectral branch;
the converse is about the explicit density, not an assumed enumeration.
from: U3_endpoint, E3_4. -/
def E3_5 : Prop :=
  (∀ x : ℝ, 0 < x → x < X →
    0 < sigma x ∧ sigma x < 1 ∧
    beta x (spectralCut x) = c x / F03.Jplus (sigma x) ∧
    1-x^2/X^2 = sigma x*(F03.Jminus (sigma x)/F03.Jplus (sigma x))^2) ∧
  (∀ s b q : ℝ, 0 < s → s < 1 → 0 < b → 0 < q →
    b = q/F03.Jplus s → 1-8/q^2 = s*(F03.Jminus s/F03.Jplus s)^2 →
    F03.moment (s*b^2) (b^2) 1 = q ∧
      F03.densityMass (s*b^2) (b^2) (F03.inversionDensity (s*b^2) (b^2)) = 1)

/-- U3.elliptic, p.31. Uniform holomorphic slit-sector estimates and one glued
inverse germ agreeing with the real branch. Reuses F03 concrete integrals.
from: E3_5; X-Rouche for inversion. -/
def U3_elliptic : Prop :=
  (∀ eps : ℝ, 0 < eps → eps < π →
    (∃ R : ℝ, 0 < R ∧
      DifferentiableOn ℂ F03.complexJplus (F03.smallSector eps R) ∧
      DifferentiableOn ℂ F03.complexJminus (F03.smallSector eps R)) ∧
    Tendsto F03.complexJplus (F03.sectorFilter eps) (𝓝 (2/(π:ℂ))) ∧
    Asymptotics.IsBigO (F03.sectorFilter eps) (deriv F03.complexJplus)
      (fun z : ℂ => log (1/‖z‖))) ∧
  F03.SectorEquivalent F03.complexJminus (fun z => Complex.log (1/z)/(π:ℂ)) ∧
  F03.SectorEquivalent (deriv F03.complexJminus) (fun z => -1/((π:ℂ)*z)) ∧
  ∃ S : ℂ → ℂ, InverseBranch S

/-- U3.momentDerivative, p.31 (general p is also needed on p.174). Actual disk
moments differentiated with moving endpoints, locally in c>cStar. No derivative
or domination hypothesis is assumed. from: E3_4, E3_5, X-Plemelj. -/
def U3_momentDerivative : Prop := ∃ q₀ : ℝ, cStar < q₀ ∧
  ∀ q ∈ Ioo cStar q₀,
    let x := 1/(2*q)
    eta x = q^2/(F03.Jplus (sigma x)*F03.Jminus (sigma x)) ∧
    (∀ t ∈ Ioo (A x) (betaSq x),
      HasDerivAt (fun u : ℝ => r (1/(2*u)) t)
        ((t-eta x)/(2*π*F03.cutRoot (A x) (betaSq x) t)) q) ∧
    (∀ p : ℕ, 1 ≤ p → HasDerivAt (fun u : ℝ => F p (1/(2*u)))
      ((p:ℝ)*F (p-1) x + (1/4)*F03.angleAverage (fun theta =>
        let U := F03.arcSqrt (A x) (betaSq x) theta
        (q-U)^p*(U-eta x/U))) q)

/-- E3.6, p.31. A holomorphic continuation of the actual even disk series
has the sector-uniform second derivative equivalent. δ=1-z preserves this
second derivative. from: U3_elliptic, U3_momentDerivative, E3_5. -/
def E3_6 : Prop := ∃ H : ℂ → ℂ, SectorContinuation H ∧
  F03.SectorEquivalent (deriv (deriv H))
    (fun delta => 4*(π:ℂ)^2/(delta*Complex.log (1/delta)^2))

/-- U3.core, p.31. Root-protected pruning and weighted trees give the series
factorization and analytic continuation at every other circle point. This
alone does not assume the local singular expansion at 1. Repair G3.
from: E3_2, U3_tutte. -/
def U3_core : Prop :=
  (DifferentiableOn ℂ treeSeries (Metric.ball 0 (1/12))) ∧
  (∀ w ∈ Metric.ball (0:ℂ) (1/12), treeSeries w = 1+3*w*treeSeries w^2) ∧
  (∀ w ∈ Metric.ball (0:ℂ) (X^2), sphereSeries w = coreSeries (w*treeSeries w^2)) ∧
  Summable (fun n : ℕ => coreCoefficient n * (X^2*(treeSeries (X^2)).re^2)^n) ∧
  (∀ w : ℂ, ‖w‖ = X^2 → w ≠ (X^2:ℝ) →
    ‖w*treeSeries w^2‖ < X^2*(treeSeries (X^2)).re^2) ∧
  (∀ z : ℂ, ‖z‖ = 1 → z ≠ 1 → ∃ R : ℝ, 0 < R ∧ ∃ H : ℂ → ℂ,
    DifferentiableOn ℂ H (Metric.ball z R) ∧
    ∀ w ∈ Metric.ball z R, ‖w‖ < 1 → H w = G w)

/-- Specialized X-FO obligation. GENERAL holomorphic functions; no positivity
or Tauberian replacement. This is the correct F02 statement, restated as Prop
without importing that file. from: Cauchy/Hankel transfer. -/
def transfer_log_inverse_square : Prop := ∀ (H : ℂ → ℂ) (R theta : ℝ) (q : ℂ),
  1 < R → 0 < theta → theta < π/2 →
  DifferentiableOn ℂ H (F02.deltaDomain R theta) →
  Tendsto (fun z => H z*(1-z)*Complex.log (1-z)^2) (F02.atSingularity R theta) (𝓝 q) →
  Tendsto (fun n => F02.coefficient H n*(log n:ℂ)^2) atTop (𝓝 q)

/-- L3.4, pp.30–31. Inverse branch, disk singularity and all-size coefficient
asymptotic. from: U3_elliptic, E3_6, E3_1a. -/
def L3_4 : Prop := U3_elliptic ∧ E3_6 ∧ E3_1a
end CriticalFK.S03
