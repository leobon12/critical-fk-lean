import CriticalFK.S04DefsBoundaryDerivative

/-! Section 4.2, local chaos and moments. Near-critical windows are chosen
AFTER the interval and moment order. Corrections are allowed to depend on
the Gaussian field; their exponential-moment hypothesis is explicit. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc
open scoped ENNReal Classical

namespace CriticalFK.S04

/-- U4.2-local-chaos, pp.34–35: the normalized local boundary chaos has a
measurable, locally finite, positive diffuse full-support critical limit.
The boundary normalization is νγ/(2-γ), not νγ/[2(2-γ)].
from: E2.1, L2.2, X-Powell-limit, X-JSW-critical, X-DRSV-critical-support,
X-DS-GMC. Interior critical chaos is the S01-owned canonical object;
no second planar definition is introduced. -/
def U4_2_local_chaos : Prop :=
  (∀ (U : Window) (I : Set ℝ), FlatEdge U I →
    LimitSpec I (LocGFFEdge U I) (fun γ => boundaryBelow γ I) (boundaryCritical U I) ∧
    ∀ P : Measure (Fld U), IsProbabilityMeasure P → LocGFFEdge U I P →
      (∀ᵐ h ∂P, (∀ x, boundaryCritical U I h {x} = 0) ∧
        ∀ O : Set ℝ, IsOpen O → O.Nonempty → O ⊆ I → 0 < boundaryCritical U I h O)) ∧
  (∀ U : Window, ∀ P : Measure (Fld U), IsProbabilityMeasure P → LocGFF U P →
    CriticalFK.S01.CriticalLimits U P) ∧
  (∀ x r : ℝ, 0 < r → ∀ f : ℝ → ℝ, Continuous f → HasCompactSupport f →
    tsupport f ⊆ Ioo (x-r) (x+r) →
    InProbability (gffLaw (ballW x r) (fun _ => 0)) (𝓝[>] (0:ℝ))
      (fun ε Z => boundaryDerivativePair (S03F1.evenFld (ballW x r) Z) ε f)
      (fun Z => ∫ y, f y ∂boundaryCritical (halfBallW x r) (Ioo (x-r) (x+r))
        (S03F1.evenFld (halfBallW x r) Z))) ∧
  ∀ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω), IsProbabilityMeasure P →
    ∀ (U : Window) (I : Set ℝ) (H : Ω → Fld U) (u : ℝ → Ω → ℂ → ℝ) (v : Ω → ℂ → ℝ),
      FlatEdge U I → Measurable H → LocGFFEdge U I (P.map H) →
      Measurable (fun p : ℝ × Ω × ℂ => u p.1 p.2.1 p.2.2) →
      Measurable (fun p : Ω × ℂ => v p.1 p.2) →
      (∀ᵐ ω ∂P, ContinuousOn (v ω) (points U ∪ onLine I) ∧
        ∀ γ ∈ Ioo (0 : ℝ) 2, ContinuousOn (u γ ω) (points U ∪ onLine I)) →
      (∀ K : Set ℂ, IsCompact K → K ⊆ points U ∪ onLine I →
        InProbability P (𝓝[<] (2 : ℝ))
          (fun γ ω => compactSup K (fun z => u γ ω z - v ω z)) (fun _ => 0)) →
      LocalMeasureProbability P I (𝓝[<] (2 : ℝ))
        (fun γ ω => boundaryBelow γ I (H ω + regular U (u γ ω)))
        (fun ω => (boundaryCritical U I (H ω)).withDensity
          (fun x => ENNReal.ofReal (Real.exp (v ω (x : ℂ)))))

/-- L4.1 positive-moment packet, p.35. Some p₀>0, not all p<1.
from: U4.2-local-chaos, L2.4, X-DS-GMC. -/
def L4_1_positive : Prop :=
  ∀ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
    (x r a b : ℝ) (Z : Ω → Fld (ballW x r)) (u : Ω → ℂ → ℝ),
    InnerInterval x r a b → GFF P Z (fun _ => 0) →
    (∀ K : Set ℂ, IsCompact K → K ⊆ Metric.ball (x : ℂ) r ∩ {z | 0 ≤ z.im} →
      ControlledCorrection P K u) →
    let H := fun ω => S03F1.evenFld (halfBallW x r) (Z ω) + regular (halfBallW x r) (u ω)
    ∃ p₀ γ₀ : ℝ, 0 < p₀ ∧ Subcritical γ₀ ∧ ∃ C : ℝ≥0∞, C < ⊤ ∧
      ∀ p ∈ Ioc (0 : ℝ) p₀, ∀ γ ∈ Ioc γ₀ 2,
        ∫⁻ ω, (boundaryInitial γ (Ioo (x-r) (x+r)) (H ω) (Icc a b)) ^ p ∂P ≤ C

/-- L4.1 inverse-moment packet, p.35. Every fixed q>0 and nonempty open
interval, with the constants/window permitted to depend on q.
from: U4.2-local-chaos, L2.4, X-DS-GMC. -/
def L4_1_inverse : Prop :=
  ∀ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
    (x r a b : ℝ) (Z : Ω → Fld (ballW x r)) (u : Ω → ℂ → ℝ),
    InnerInterval x r a b → GFF P Z (fun _ => 0) →
    (∀ K : Set ℂ, IsCompact K → K ⊆ Metric.ball (x : ℂ) r ∩ {z | 0 ≤ z.im} →
      ControlledCorrection P K u) →
    let H := fun ω => S03F1.evenFld (halfBallW x r) (Z ω) + regular (halfBallW x r) (u ω)
    ∀ q : ℝ, 0 < q → ∃ γ₀ : ℝ, Subcritical γ₀ ∧ ∃ C : ℝ≥0∞, C < ⊤ ∧
      ∀ γ ∈ Ioc γ₀ 2,
        ∫⁻ ω, (boundaryInitial γ (Ioo (x-r) (x+r)) (H ω) (Ioo a b)) ^ (-q) ∂P ≤ C

/-- L4.1, p.35: normalized boundary masses have a small positive moment
and all inverse moments, uniformly near two, including the limiting masses.
from: U4.2-local-chaos, L2.4; packets L4_1_positive, L4_1_inverse. -/
def L4_1 : Prop := L4_1_positive ∧ L4_1_inverse

/-- U4.2-coarse-tilt, p.35: dividing out the semicircle/dilation factor
preserves inverse moments under each bounded endpoint tilt. The interval
stays a controlled positive rescaled distance from the insertion point.
from: L4.1, X-DS-GMC. -/
def U4_2_coarse_tilt : Prop :=
  ∀ q Λ d D : ℝ, 0 < q → 0 ≤ Λ → 0 < d → d < D →
    ∃ γ₀ : ℝ, Subcritical γ₀ ∧ ∃ C : ℝ≥0∞, C < ⊤ ∧
      ∀ γ ∈ Ioc γ₀ 2, ∀ t : ℝ, 0 ≤ t → ∀ x ∈ testInterval,
      ∀ a b : ℝ, d ≤ a → a < b → b ≤ D → d ≤ b-a →
      ∀ lam : ℝ, |lam| ≤ Λ →
        IsProbabilityMeasure (gaussianTilt lam t x) ∧
        ∫⁻ h, coarseMass γ t x a b h ^ (-q) ∂gaussianTilt lam t x ≤ C

/-- L4.2 subcritical packet, pp.35–36: every fixed compact concentric disk
has a uniformly bounded normalized Dirichlet moment of some order >1/2.
from: E2.1, L2.4, X-DS-GMC. -/
def L4_2_subcritical : Prop :=
  ∀ (z : ℂ) (r R : ℝ), 0 < r → r < R →
    ∃ p γ₀ : ℝ, p ∈ Ioo (1/2 : ℝ) 1 ∧ Subcritical γ₀ ∧
      ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ γ ∈ Ioo γ₀ 2,
        ∫⁻ h, (qArea γ h (Metric.closedBall z r) /
          ENNReal.ofReal (2 * gap γ)) ^ p ∂gffLaw (ballW z R) (fun _ => 0) ≤ C

/-- L4.2 limit packet: ANY measurable in-probability limit of the same
compact mass inherits that moment. This is the S01 interface, not an
assumed analytic moment theorem or a second definition of critical chaos.
from: E2.1, L4_2_subcritical, Fatou. -/
def L4_2_critical : Prop :=
  ∀ (z : ℂ) (r R : ℝ), 0 < r → r < R →
    ∀ M : Fld (ballW z R) → ℝ≥0∞, Measurable M →
      (∀ᵐ h ∂gffLaw (ballW z R) (fun _ => 0), M h < ⊤) →
      InProbability (gffLaw (ballW z R) (fun _ => 0)) (𝓝[<] (2 : ℝ))
        (fun γ h => (qArea γ h (Metric.closedBall z r) /
          ENNReal.ofReal (2 * gap γ)).toReal) (fun h => (M h).toReal) →
      ∃ p : ℝ, p ∈ Ioo (1/2 : ℝ) 1 ∧
        ∫⁻ h, M h ^ p ∂gffLaw (ballW z R) (fun _ => 0) < ⊤

/-- Concrete critical mass, using the sole S01-owned derivative chaos.
from: E2.1, L4_2_subcritical, L4_2_critical. -/
def L4_2_critical_mass : Prop :=
  ∀ (z : ℂ) (r R : ℝ), 0 < r → r < R →
    ∃ p : ℝ, p ∈ Ioo (1/2:ℝ) 1 ∧
      ∫⁻ h, CriticalFK.S01.criticalChaos h (Metric.closedBall z r) ^ p
        ∂gffLaw (ballW z R) (fun _ => 0) < ⊤

/-- L4.2, pp.35–36. The zero-boundary GFF is observed strictly inside its
domain; this asserts no uniform bound up to a free boundary.
from: E2.1, L2.4; packets L4_2_subcritical, L4_2_critical. -/
def L4_2 : Prop := L4_2_subcritical ∧ L4_2_critical ∧ L4_2_critical_mass

end CriticalFK.S04
