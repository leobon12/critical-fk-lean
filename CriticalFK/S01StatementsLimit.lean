import CriticalFK.S01StatementsCylinder
import CriticalFK.S01DefsPullback
import CriticalFK.S01DefsSampling

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.S01

/-- L2.5, p.16: full finite-measure convergence on the compactified cylinder,
positive finite limiting total, no end mass, uniform moment, and L¹ tilt convergence.
The same limit holds with zero drift on the subcritical side.
from: E2_1, U2_1_Shift, U2_2_Coupling, L2_4, E2_4, U2_3_Tail, U2_3_Tilt. -/
def L2_5 : Prop :=
  Measurable lateralCritical ∧
  (∀ᵐ ω ∂shapeLaw, GoodChaos deletedPlane (lateralCritical ω) ∧
    GoodChaos deletedPlane (criticalCylinderMeasure ω) ∧ positiveFinite (criticalTotal ω) ∧
    (criticalCylinderMeasure ω).map pt {pt 0} = 0 ∧
    (criticalCylinderMeasure ω).map pt {pole} = 0) ∧
  CompactifiedConvergence shapeLaw (𝓝[<] (2 : ℝ))
    (fun γ => shapeMeasure γ (drift γ)) criticalCylinderMeasure ∧
  CompactifiedConvergence shapeLaw (𝓝[<] (2 : ℝ))
    (fun γ => shapeMeasure γ 0) criticalCylinderMeasure ∧
  NearTwo (fun γ => ∀ᵐ ω ∂shapeLaw, positiveFinite (L_gamma γ ω)) ∧
  (∃ s ∈ Ioo (0 : ℝ) 1, ∃ C > 0,
    NearTwo (fun γ => Moment shapeLaw s (L_gamma γ) ≤ ENNReal.ofReal C)) ∧
  TendstoInMeasure shapeLaw (fun γ ω => (L_gamma γ ω).toReal) (𝓝[<] (2 : ℝ))
    (fun ω => (criticalTotal ω).toReal) ∧
  Tendsto (fun γ => ∫ ω, |(tiltWeight γ ω).toReal - 1| ∂shapeLaw)
    (𝓝[<] (2 : ℝ)) (𝓝 0) ∧
  Tendsto (fun γ => ∫ ω, |(tiltDensity γ ω).toReal - 1| ∂shapeLaw)
    (𝓝[<] (2 : ℝ)) (𝓝 0) ∧
  Tendsto (fun γ => variationDistance (tiltedShapeLaw γ) shapeLaw)
    (𝓝[<] (2 : ℝ)) (𝓝 0)

/-- E2.5, p.16: h_C=G⊥−R₀−(log L)/2 and ν_C=L⁻¹ exp(−2R₀)m⊥;
ν_C is a diffuse full-support probability measure with zero end atoms.
from: L2_5. -/
def E2_5 : Prop :=
  Measurable criticalCylinderField ∧ Measurable normalizedCylinderArea ∧
  ∀ᵐ ω ∂shapeLaw,
    criticalCylinderField ω = shift (cylinderShape 0 ω) (-Real.log (criticalTotal ω).toReal / 2) ∧
    normalizedCylinderArea ω = (criticalTotal ω)⁻¹ •
      (lateralCritical ω).withDensity
        (fun z => ENNReal.ofReal (Real.exp (-2 * radialDeficit 0 ω (Real.log ‖z‖)))) ∧
    IsProbabilityMeasure (normalizedCylinderArea ω) ∧
    GoodChaos deletedPlane (normalizedCylinderArea ω) ∧
    (normalizedCylinderArea ω).map pt {pt 0} = 0 ∧
    (normalizedCylinderArea ω).map pt {pole} = 0

/-- U2.4-Scalar, p.17: the +Q log cosh round correction and joint convergence
of norm fields and weak probability areas on the same unweighted coupling.
from: E2_3, E2_5, U2_1_Lateral, L2_5. -/
def U2_4_Scalar : Prop :=
  AEMeasurable criticalCylinderState shapeLaw ∧
  (∀ᵐ ω ∂shapeLaw, RoundCylinderRep 2 (criticalCylinderField ω)
    (criticalCylinderState ω).1 ∧
    ((criticalCylinderState ω).2 : Measure ST2.Sphere) = (normalizedCylinderArea ω).map pt) ∧
  NearTwo (fun γ => AEMeasurable (subcriticalCylinderState γ) shapeLaw ∧
    ∀ᵐ ω ∂shapeLaw,
      RoundCylinderRep (ST2.QGamma γ) (cylinderField γ ω) (subcriticalCylinderState γ ω).1 ∧
      ((subcriticalCylinderState γ ω).2 : Measure ST2.Sphere) =
        ((L_gamma γ ω)⁻¹ • shapeMeasure γ (drift γ) ω).map pt) ∧
  TendstoInMeasure shapeLaw (fun γ ω => (subcriticalCylinderState γ ω).1)
    (𝓝[<] (2 : ℝ)) (fun ω => (criticalCylinderState ω).1) ∧
  ∀ φ : C(ST2.Sphere, ℝ), TendstoInMeasure shapeLaw
    (fun γ ω => ∫ x, φ x ∂(subcriticalCylinderState γ ω).2)
    (𝓝[<] (2 : ℝ)) (fun ω => ∫ x, φ x ∂(criticalCylinderState ω).2)

/-- U2.4-Pullback, p.17: general smoothly varying orientation-preserving
sphere diffeomorphisms act continuously on H⁻¹, including the Jacobian charge.
The inverse Jacobian in test transport and all derivatives in chart convergence
are explicit. The final clauses give joint measurability and Möbius normalization.
from: Sobolev duality, smooth approximation, finite-dimensional Möbius formulas. -/
def U2_4_Pullback : Prop :=
  (∀ (g : ST2.Sphere → ℝ), SmoothSphereFunction g →
    MemLp (sphereFunctionJet g) 2 volume ∧ sphereFunctionJetLp g ∈ ST2.hOneSubmodule) ∧
  (∀ f : ST2.Sphere ≃ₜ ST2.Sphere, SmoothPositiveDiffeomorphism f →
    TestTransportSpec f (testTransport f) ∧
    ∀ q : ℝ, ∀ H : ST2.HMinusOne, ST2.IsMobius f →
      chargedPullback q f H = ST2.recoordinate q H f) ∧
  (∀ (f : ℕ → ST2.Sphere ≃ₜ ST2.Sphere) (g : ST2.Sphere ≃ₜ ST2.Sphere),
    (∀ n, SmoothPositiveDiffeomorphism (f n)) → SmoothPositiveDiffeomorphism g →
    SmoothDiffeomorphismConvergence f g →
    ∀ (H : ℕ → ST2.HMinusOne) (K : ST2.HMinusOne), Tendsto H atTop (𝓝 K) →
    Tendsto (fun n => scalarPullback (f n) (H n)) atTop (𝓝 (scalarPullback g K)) ∧
    ∀ q : ℕ → ℝ, Tendsto q atTop (𝓝 2) →
      Tendsto (fun n => chargedPullback (q n) (f n) (H n))
        atTop (𝓝 (chargedPullback 2 g K))) ∧
  Measurable (fun x : ℝ × SmoothDiffeomorphism × ST2.HMinusOne =>
    chargedPullback x.1 x.2.1.val x.2.2) ∧
  (∀ p : Fin 3 → ST2.Sphere, ST2.DistinctMarks p →
    SmoothPositiveDiffeomorphism (ST2.normalizingMap p)) ∧
  (∀ (p : ℕ → Fin 3 → ST2.Sphere) (q : Fin 3 → ST2.Sphere),
    (∀ n, ST2.DistinctMarks (p n)) → ST2.DistinctMarks q → Tendsto p atTop (𝓝 q) →
      SmoothDiffeomorphismConvergence (fun n => ST2.normalizingMap (p n)) (ST2.normalizingMap q)) ∧
  Measurable (fun x : (Fin 3 → ST2.Sphere) × ST2.Sphere =>
    ST2.normalizingMap x.1 x.2)

/-- U2.4-Resampling, p.17: the actual critical three-mark kernel preserves
the law, including measurable random field and area coordinate rules.
from: P2_6 (its law with three fresh samples: drawing them again gives the same law). -/
def U2_4_Resampling : Prop := ST2.ResamplingInvariant ST2.Pcrit

/-- P2.6, pp.16–17: the prescribed ST2 marked subcritical laws (three fresh area marks) converge uniquely in
norm-field × weak-area topology; the limit is the critical cylinder field (2.5) with three fresh area marks.
The explicit equality with ST2.Pcrit is a proof obligation.
from: ST2.SubcriticalSetupAll, L2_3, L2_5, E2_5, U2_4_Scalar, U2_4_Pullback, U2_4_Sampling. -/
def P2_6 : Prop :=
  (∀ γ : ℝ, ST2.Subcritical γ → ST2.SubcriticalSetup γ) ∧
  IsProbabilityMeasure tripleSampleLaw ∧
  AEMeasurable tripleMarkedState tripleSampleLaw ∧
  (∀ᵐ x ∂tripleSampleLaw, ST2.DistinctMarks x.2 ∧ ∀ i, x.2 i ≠ pt 0 ∧ x.2 i ≠ pole) ∧
  cylinderLimitLaw = (ST2.Pcrit : Measure ST2.State) ∧
  ST2.ConvergesInLaw ST2.subcriticalLaw ST2.Pcrit ∧
  (∀ L : ST2.Law, ST2.ConvergesInLaw ST2.subcriticalLaw L → L = ST2.Pcrit) ∧
  ST2.ResamplingInvariant ST2.Pcrit

/-- P2.6 in the words of (2.5), p.17: the two ends sent to 0 and ∞ and one additional area sample sent to 1 give
the same law. Not needed for Theorem 1.1; used for the old ends on p.179.
from: P2_6, X-DMS Proposition A.13 (the two ends are independent area samples), below γ = 2 and in the limit. -/
def P2_6_ends : Prop :=
  IsProbabilityMeasure endSampleLaw ∧
  AEMeasurable endMarkedState endSampleLaw ∧
  (∀ᵐ x ∂endSampleLaw, x.2 ≠ pt 0 ∧ x.2 ≠ pole) ∧
  endSampleLaw.map endMarkedState = (ST2.Pcrit : Measure ST2.State)

end CriticalFK.S01
