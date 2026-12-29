import CriticalFK.S16DefsGaussianSamplers
import CriticalFK.S14DefsFields
import CriticalFK.S10DefsField

/-! Full-field comparisons, pp.154–155. The actual sampler laws are S16's
samplers of S01's fields. There is no area-one law in this module. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.S16

/-- The qualitative full-field conclusion, with J and all gauge/end parameters
retained. Positive Palm and mark densities are covered by SameFieldClass. -/
def FullShiftStability : Prop :=
  ∀ (G : Type) [MeasurableSpace G] (gauge : Measure G) [IsProbabilityMeasure gauge]
    (height position : Measure ℝ) [IsProbabilityMeasure height] [IsProbabilityMeasure position],
    S14.SameFieldClass height volume → S14.SameFieldClass position volume →
    ∀ (P : Measure (S01.CylinderField × S10.AuxiliaryField × G))
      (U : Window) (f : ℂ → ℝ),
      S14.SameFieldClass P ((maximumSampler height position).prod
        (S10.auxiliaryLaw.prod gauge)) →
      IsCompact (closure (points U)) → closure (points U) ⊆ points deletedPlane →
      DirichletShift U f → S14.SameFieldClass
        (P.map (fun x => (addCylinder f x.1,x.2))) P

/-- Uniform finite-recipe comparison. Λ is chosen before the shell, endpoints,
and recipes. Energy is bounded; the entire exterior is retained. -/
def QuantitativeSlabComparison : Prop :=
  ∀ (k : ℕ) (Emax ε : ℝ), 0 ≤ Emax → 0 < ε →
    ∃ Λ : ℝ, 1 ≤ Λ ∧ ∀ (m K : ℝ) (ends : Measure (ℝ × ℝ))
      [IsProbabilityMeasure ends] (f : Fin k → ℂ → ℝ), 0 < m →
      (∀ᵐ xy ∂ends, xy.1 < K ∧ xy.2 < K) →
      (∀ i, smoothInteriorShift (S01.slabWindow (-m) m) (f i) ∧ shiftEnergy (f i) ≤ Emax) →
      let Q := slabSampler m K ends
      ∃ A : Set S01.CylinderField, MeasurableSet A ∧
        ENNReal.ofReal (1-ε) ≤ Q A ∧
        (∀ i, ENNReal.ofReal (1-ε) ≤ (Q.map (addCylinder (f i))) A) ∧
        ∀ h ∈ A, ∀ i,
          ENNReal.ofReal Λ⁻¹ ≤ gaussianLikelihood (shiftEnergy (f i)) (dirichletPairing (f i) h) ∧
          gaussianLikelihood (shiftEnergy (f i)) (dirichletPairing (f i) h) ≤ ENNReal.ofReal Λ

/-- P8.9, pp.154–155. Compact deterministic Cameron–Martin changes preserve
the arbitrary-area full-field class. Finite bounded-energy smooth recipes have
uniform likelihood bounds under the chosen slab law, including its exterior.
from: L2.3, L2.5, L2.7, P5.9, U8.9a, U8.9b, U8.9c, FullShiftAssembly.
Repair: Hilbert-space shifts are included; quantitative bounds are not claimed
uniformly under the original area-tilted sphere law. -/
def P8_9 : Prop := FullShiftStability ∧ QuantitativeSlabComparison

/-- U8.9a, pp.154–155. Randomizing both maximum position and height with
positive densities gives the full-path bridge-and-tail measure class. The
interior bridge is ordinary, so it may exceed K.
from: L2.3, L2.5, L2.7, P5.9, U8.9b, X-BMMaximum. -/
def U8_9a : Prop :=
  ∀ (height position : Measure ℝ) [IsProbabilityMeasure height] [IsProbabilityMeasure position],
    S14.SameFieldClass height volume → S14.SameFieldClass position volume →
    (maximumSampler height position ≪ bridgeMixture) ∧
    (∀ (m K : ℝ) (ends : Measure (ℝ × ℝ)) [IsProbabilityMeasure ends], 0 < m →
      S14.SameFieldClass ends (volume.restrict (Iio K ×ˢ Iio K)) →
      IsProbabilityMeasure (slabSampler m K ends) ∧
      slabSampler m K ends ≪ maximumSampler height position) ∧
    S14.SameFieldClass (maximumSampler height position) bridgeMixture

/-- U8.9b, p.155. The higher-barrier BES(3) tail stays below the lower barrier
with probability (M₋−x)/(M₊−x), and conditioning gives exactly the lower law.
from: X-Bessel. Equality is on full continuous half-line paths. -/
def U8_9b : Prop :=
  ∀ x lower upper : ℝ, x < lower → lower < upper →
    IsProbabilityMeasure (tailLaw upper x) ∧
    IsProbabilityMeasure (tailLaw lower x) ∧ MeasurableSet (avoidsBarrier lower) ∧
    0 < (lower-x)/(upper-x) ∧ (lower-x)/(upper-x) < 1 ∧
    tailLaw upper x (avoidsBarrier lower) = ENNReal.ofReal ((lower-x)/(upper-x)) ∧
    samplingMeasure ((tailLaw upper x).restrict (avoidsBarrier lower)) = tailLaw lower x ∧
    (tailLaw upper x).restrict (avoidsBarrier lower) =
      ENNReal.ofReal ((lower-x)/(upper-x)) • tailLaw lower x

/-- Exact Gaussian formula on the chosen slab, retaining endpoints/exterior.
The conditional bridge mean is harmonic, so there is no extra mean term. -/
def SlabGaussianFormula : Prop :=
  ∀ (m K : ℝ) (ends : Measure (ℝ × ℝ)) [IsProbabilityMeasure ends]
    (f : ℂ → ℝ), 0 < m → (∀ᵐ xy ∂ends, xy.1 < K ∧ xy.2 < K) →
    smoothInteriorShift (S01.slabWindow (-m) m) f →
    let Q := slabSampler m K ends
    IsProbabilityMeasure Q ∧ 0 ≤ shiftEnergy f ∧ Measurable (dirichletPairing f) ∧
    Q.map (dirichletPairing f) = gaussianReal 0 (Real.toNNReal (shiftEnergy f)) ∧
    Q.map (addCylinder f) = Q.withDensity (fun h =>
      gaussianLikelihood (shiftEnergy f) (dirichletPairing f h)) ∧
    (∀ h, exteriorReader (S01.slabWindow (-m) m) (addCylinder f h) =
      exteriorReader (S01.slabWindow (-m) m) h) ∧
    (Q.map (fun h => (exteriorReader (S01.slabWindow (-m) m) h, addCylinder f h))) =
      (Q.withDensity (fun h => gaussianLikelihood (shiftEnergy f) (dirichletPairing f h))).map
        (fun h => (exteriorReader (S01.slabWindow (-m) m) h,h))

/-- U8.9c, p.155. Gaussian likelihood exp(L−E/2), with Var L=E and energy
(2π)⁻¹∫|∇f|², gives high-probability forward/inverse bounds for finitely many
bounded-energy recipes. A clipped input gives domination, not the same density.
from: U8.9a, X-CM. -/
def U8_9c : Prop :=
  SlabGaussianFormula ∧ QuantitativeSlabComparison ∧
  (∀ (m K : ℝ) (ends : Measure (ℝ × ℝ)) [IsProbabilityMeasure ends]
    (f : ℂ → ℝ) (A : Set S01.CylinderField), 0 < m →
    (∀ᵐ xy ∂ends, xy.1 < K ∧ xy.2 < K) →
    smoothInteriorShift (S01.slabWindow (-m) m) f → MeasurableSet A →
    ((slabSampler m K ends).restrict A).map (addCylinder f) ≤
      (slabSampler m K ends).withDensity
        (fun h => gaussianLikelihood (shiftEnergy f) (dirichletPairing f h)))

/-- Hilbert-space extension and countable-class assembly, not an assumed
smooth-only replacement of the printed Cameron–Martin assertion.
from: U8.9a, U8.9c, X-CM (Gaussian Hilbert-space theorem), L2.7, P5.9. -/
def FullShiftAssembly : Prop := FullShiftStability

end CriticalFK.S16
