import CriticalFK.S04Statements1
import CriticalFK.S04Statements3

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc
open scoped ENNReal Classical

namespace CriticalFK.S04

/-- U4.2-untilted-limit, p.37: common-coupling convergence of the field
and BOTH finite measures on the two-ended compactification, with uniform
moments and no escape to either end. from: U4.1-strip-law,
U4.2-local-chaos, L4.1, U4.2-whitney, U4.2-radial-tail. -/
def U4_2_untilted_limit : Prop :=
  (∀ᵐ ω ∂stripNoiseLaw, Tendsto (fun γ => stripShape γ ω)
    (𝓝[<] (2:ℝ)) (𝓝 (stripShape 2 ω))) ∧
  (∀ γ : ℝ, Subcritical γ ∨ γ = 2 →
    Measurable (fun ω => stripArea γ (stripShape γ ω)) ∧
    Measurable (fun ω => stripLengthInitial γ (stripShape γ ω)) ∧
    (∀ᵐ ω ∂stripNoiseLaw, 0 < shapeArea γ ω ∧ shapeArea γ ω < ⊤ ∧
      0 < shapePerimeter γ ω ∧ shapePerimeter γ ω < ⊤)) ∧
  MeasureProbability stripNoiseLaw (𝓝[<] (2:ℝ))
    (fun γ ω => (stripArea γ (stripShape γ ω)).map compactify)
    (fun ω => (stripArea 2 (stripShape 2 ω)).map compactify) ∧
  MeasureProbability stripNoiseLaw (𝓝[<] (2:ℝ))
    (fun γ ω => (stripLengthInitial γ (stripShape γ ω)).map compactify)
    (fun ω => (stripLengthInitial 2 (stripShape 2 ω)).map compactify) ∧
  InProbability stripNoiseLaw (𝓝[<] (2:ℝ))
    (fun γ ω => (shapeArea γ ω).toReal) (fun ω => (shapeArea 2 ω).toReal) ∧
  InProbability stripNoiseLaw (𝓝[<] (2:ℝ))
    (fun γ ω => (shapePerimeter γ ω).toReal) (fun ω => (shapePerimeter 2 ω).toReal) ∧
  (∃ q γ₀ : ℝ, 0 < q ∧ Subcritical γ₀ ∧ ∃ C : ℝ≥0∞, C < ⊤ ∧
    (∀ γ ∈ Ioc γ₀ 2, ∫⁻ ω, shapeArea γ ω ^ q + shapePerimeter γ ω ^ q ∂stripNoiseLaw ≤ C) ∧
    ∀ ε δ : ℝ, 0 < ε → 0 < δ → ∃ K : ℝ, 0 < K ∧ ∀ γ ∈ Ioc γ₀ 2,
      stripNoiseLaw {ω | ENNReal.ofReal ε <
        stripArea γ (stripShape γ ω) (slab (-K) K)ᶜ +
        stripLengthInitial γ (stripShape γ ω) (slab (-K) K)ᶜ} ≤ ENNReal.ofReal δ) ∧
  (∀ᵐ ω ∂stripNoiseLaw,
    let A := (stripArea 2 (stripShape 2 ω)).map compactify
    let B := (stripLengthInitial 2 (stripShape 2 ω)).map compactify
    A boundaryCircle = 0 ∧ A {-1, 1} = 0 ∧ B {-1, 1} = 0 ∧
    (∀ z, A {z} = 0 ∧ B {z} = 0))

/-- General vanishing-power lemma; its hypotheses are ordinary random
variable assumptions, not S04 conclusions hidden as disk hypotheses.
from: uniform integrability and convergence in probability. -/
def VanishingPowerGeneral : Prop :=
  ∀ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω), IsProbabilityMeasure P →
    ∀ (V : ℝ → Ω → ℝ≥0∞) (V₂ : Ω → ℝ≥0∞) (a : ℝ → ℝ),
      (∀ γ, Measurable (V γ)) → Measurable V₂ →
      (∀ᵐ ω ∂P, 0 < V₂ ω ∧ V₂ ω < ⊤) →
      InProbability P (𝓝[<] (2:ℝ)) (fun γ ω => (V γ ω).toReal) (fun ω => (V₂ ω).toReal) →
      (∀ᶠ γ in 𝓝[<] (2:ℝ), 0 ≤ a γ ∧ ∀ᵐ ω ∂P, 0 < V γ ω ∧ V γ ω < ⊤) →
      Tendsto a (𝓝[<] (2:ℝ)) (𝓝 0) →
      (∃ q : ℝ, 0 < q ∧ ∃ C : ℝ≥0∞, C < ⊤ ∧
        ∀ᶠ γ in 𝓝[<] (2:ℝ), ∫⁻ ω, V γ ω ^ q ∂P ≤ C) →
      Tendsto (fun γ => ∫ ω, |(V γ ω ^ a γ).toReal - 1| ∂P) (𝓝[<] (2:ℝ)) (𝓝 0) ∧
      Tendsto (fun γ => ∫ ω,
        |((V γ ω ^ a γ) / (∫⁻ w, V γ w ^ a γ ∂P)).toReal - 1| ∂P)
        (𝓝[<] (2:ℝ)) (𝓝 0)

/-- U4.2-vanishing-tilt, p.37: the raw and normalized perimeter tilts tend
to one in L1. Every positive initial-perimeter field/measure law then
converges after its constant shift. from: U4.2-untilted-limit, L2.5,
VanishingPowerGeneral. Measures here are in INITIAL boundary units. -/
def U4_2_vanishing_tilt : Prop := VanishingPowerGeneral ∧
  Tendsto (fun γ => ∫ ω, |(perimeterPower γ ω).toReal - 1| ∂stripNoiseLaw)
    (𝓝[<] (2:ℝ)) (𝓝 0) ∧
  Tendsto (fun γ => ∫ ω, |(perimeterPower γ ω / perimeterMoment γ).toReal - 1| ∂stripNoiseLaw)
    (𝓝[<] (2:ℝ)) (𝓝 0) ∧
  ∀ ℓ : ℝ, 0 < ℓ →
    let obs := fun γ ω =>
      let h := shift (stripShape γ ω) (perimeterShift γ ℓ (shapePerimeter γ ω))
      (h, finiteVersion ((stripArea γ h).map compactify),
        finiteVersion ((stripLengthInitial γ h).map compactify))
    (∀ γ : ℝ, Subcritical γ ∨ γ = 2 → Measurable (obs γ)) ∧
    WeakLaw (𝓝[<] (2:ℝ)) (fun γ => (shapeLaw γ).map (obs γ)) (stripNoiseLaw.map (obs 2))

/-- U4.2-unit-limit, p.37: bγ has a unique positive finite limit, identified
by the inverse-Gamma law; critical area is s²/E, E exponential of rate one.
from: U4.1-units, U4.2-untilted-limit, U4.2-vanishing-tilt, X-AG-area.
No first-area-moment convergence is asserted at criticality. -/
def U4_2_unit_limit : Prop :=
  0 < boundaryScaleCritical ∧
  Tendsto boundaryScaleBelow (𝓝[<] (2:ℝ)) (𝓝 boundaryScaleCritical) ∧
  (∀ b : ℝ, Tendsto boundaryScaleBelow (𝓝[<] (2:ℝ)) (𝓝 b) → b = boundaryScaleCritical) ∧
  (stripNoiseLaw.map (fun ω =>
    (shapeArea 2 ω).toReal / (shapePerimeter 2 ω).toReal ^ 2)) =
      diskAreaLaw 1 boundaryScaleCritical ∧
  ∀ s : ℝ, 0 < s →
    (criticalDisk s).map (fun d => (d.2.1 : Measure ℂ).real univ) = diskAreaLaw 1 s ∧
    diskAreaLaw 1 s = (gammaMeasure 1 1).map (fun e => s^2/e)

/-- L4.4 joint-law packet, pp.37–38. The field topology is the weak
local-distribution topology; both measures use finite weak topology on the
closed-disk realization of the two-ended strip compactification.
from: U4.2-untilted-limit, U4.2-vanishing-tilt, U4.2-unit-limit. -/
def L4_4_joint : Prop :=
  ∀ s : ℝ, 0 < s →
    (∀ γ : ℝ, Subcritical γ ∨ γ = 2 →
      Measurable (fun ω => diskState γ (diskField γ s ω)) ∧ IsProbabilityMeasure (diskLaw γ s)) ∧
    WeakLaw (𝓝[<] (2:ℝ)) (fun γ => diskLaw γ s) (criticalDisk s)

/-- L4.4 labels packet, pp.37–38. Countably many prescribed labels may
vary with γ provided each converges. Coincident labels are allowed as
labels, not as distinct chart-normalizing ends. from: LengthCoordinates,
L4_4_joint. The general inverse-CDF statement supplies uniform convergence. -/
def L4_4_labels : Prop :=
  LengthCoordinates ∧ ∀ s : ℝ, 0 < s → ∀ (t : ℝ → ℕ → ℝ) (t₂ : ℕ → ℝ),
    (∀ j, Tendsto (fun γ => t γ j) (𝓝[<] (2:ℝ)) (𝓝 (t₂ j))) →
    WeakLaw (𝓝[<] (2:ℝ)) (fun γ => labelledDiskLaw γ s (t γ))
      (labelledDiskLaw 2 s t₂)

/-- L4.4 limiting-law packet: finite positive diffuse area, no boundary
area, diffuse full-support perimeter s, no end atoms, inverse-exponential
area and surviving mark resampling. from: U4.1-marking,
U4.2-untilted-limit, U4.2-unit-limit; P3.1 only supplies the same density. -/
def L4_4_limit : Prop :=
  ∀ s : ℝ, 0 < s → MarkingIdentity 2 s ∧
    (∀ᵐ d ∂criticalDisk s,
      CircleLength d.2.2 s ∧
      0 < (d.2.1 : Measure ℂ) univ ∧
      (d.2.1 : Measure ℂ) (Metric.closedBall 0 1)ᶜ = 0 ∧
      (d.2.1 : Measure ℂ) boundaryCircle = 0 ∧
      (∀ z, (d.2.1 : Measure ℂ) {z} = 0) ∧
      (d.2.1 : Measure ℂ) {-1, 1} = 0 ∧ (d.2.2 : Measure ℂ) {-1, 1} = 0) ∧
    (criticalDisk s).map (fun d => (d.2.1 : Measure ℂ).real univ) = diskAreaLaw 1 s ∧
    splitLaw 2 s = (sampledRootLaw 2 s).prod (volume.restrict (Ioo (0:ℝ) 1)) ∧
    ∀ t ∈ Ioo (0:ℝ) 1,
      (prescribedTargetLaw 2 s t).map Prod.fst = sampledRootLaw 2 s ∧
      (auxiliaryMarkLaw 2 s t).map Prod.fst = prescribedTargetLaw 2 s t

/-- L4.4, pp.37–38: full disk convergence including prescribed labels and
all the printed properties of the limiting positive-perimeter disk.
from: U4.1-marking, U4.2-untilted-limit, U4.2-vanishing-tilt,
U4.2-unit-limit, P3.1; packets L4_4_joint, L4_4_labels, L4_4_limit. -/
def L4_4 : Prop := L4_4_joint ∧ L4_4_labels ∧ L4_4_limit

end CriticalFK.S04
