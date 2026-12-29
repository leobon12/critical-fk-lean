import CriticalFK.S11DefsGaussian

noncomputable section
open Set MeasureTheory ProbabilityTheory IGBlueprint
open scoped ENNReal
namespace CriticalFK.S11

/-- U6.collarTilt-Gaussian, p. 105. The two collar laws lie in a common
product class, including shared rough boundary. Slit domains are allowed
as D and T; no equivalence on the inserted trace is asserted.
Repair: prove the cutoff weak-Dirichlet energy adapter, not just interior
absolute continuity. from: L6.4; X-GFFDomain. -/
def U6_collarTilt_gaussian : Prop :=
  ∀ (D T A B O : Window) (m n : ℂ → ℝ), SharedBoundaryCollars D T A B O m n →
    Equivalent (collarLaw D A B m) (collarLaw T A B n) ∧
    Equivalent (collarLaw D A B m)
      (((collarLaw D A B m).map Prod.fst).prod ((collarLaw D A B m).map Prod.snd))

/-- U6.collarTilt-ratio, p. 105. In any product reference class, the four
one-sided insertion/domain-change densities force one scalar ratio.
This measure lemma stays general. from: L6.4; X-GFFDomain,
IGBlueprint.Lib.N22_1.seam_weight_eq. -/
def U6_collarTilt_ratio : Prop :=
  ∀ (X Y : Type) [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y), IsProbabilityMeasure μ → IsProbabilityMeasure ν →
  ∀ (W P Wa Pa : Measure (X × Y)), SigmaFinite W → Equivalent W (μ.prod ν) →
  ∀ (R Ra : Y → ℝ) (α β : X → ℝ),
    Measurable R → Measurable Ra → Measurable α → Measurable β →
    (∀ᵐ z ∂μ.prod ν, 0 < R z.2 ∧ 0 < Ra z.2 ∧ 0 < α z.1 ∧ 0 < β z.1) →
    P = W.withDensity (fun z => ENNReal.ofReal (R z.2)) →
    Wa = W.withDensity (fun z => ENNReal.ofReal (α z.1)) →
    Pa = Wa.withDensity (fun z => ENNReal.ofReal (Ra z.2)) →
    Pa = P.withDensity (fun z => ENNReal.ofReal (β z.1)) →
    ∃ c : ℝ, 0 < c ∧
      Wa.withDensity (fun z => ENNReal.ofReal (R z.2)) = ENNReal.ofReal c • Pa

/-- U6.collarTilt-Bayes, p. 105. ONE normalized positive base density gives
all tested conditional slit laws. The outside filling uses its unchanged
conditional kernel. Prefixes may live in any standard Borel coding.
`T` is s-finite: its values at null prefixes are not controlled by the hypotheses, and
`compProd` with a kernel which is not s-finite is zero.
from: U6.collarTilt-ratio, Dirichlet Markov disintegration. -/
def U6_collarTilt_bayes : Prop :=
  ∀ (A X : Type) [MeasurableSpace A] [MeasurableSpace X]
    (μ : Measure A) (K T : Kernel A X) (R : X → ℝ≥0∞),
    IsProbabilityMeasure μ → IsSFiniteKernel T → Measurable R →
    (∀ᵐ a ∂μ, IsProbabilityMeasure (K a)) →
    (∀ᵐ p ∂μ.compProd K, 0 < R p.2 ∧ R p.2 < ⊤) →
    (∫⁻ p, R p.2 ∂μ.compProd K) = 1 →
    (∀ᵐ a ∂μ, T a = (∫⁻ x, R x ∂K a)⁻¹ • (K a).withDensity R) →
    let Q := (μ.compProd K).withDensity (fun p => R p.2)
    IsProbabilityMeasure Q ∧ Q = (Q.map Prod.fst).compProd T

/-- U6.collarTilt, p. 105. Rough-boundary Gaussian equivalence, constant
seam ratio and common positive tilt are all retained. from: L6.4;
X-GFFDomain. These clauses do not condition jointly on two true pasts. -/
def U6_collarTilt : Prop :=
  U6_collarTilt_gaussian ∧ U6_collarTilt_ratio ∧ U6_collarTilt_bayes

end CriticalFK.S11
