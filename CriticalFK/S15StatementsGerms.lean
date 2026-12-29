import CriticalFK.S15DefsBirth

noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.S15
variable {Ω : Type} [MeasurableSpace Ω]

/-- L8.2, pp.144–145. For the fixed actual extracted profile data, every bounded
jointly measurable local germ reading has germ-measurable conditional kernels,
two-point product laws and a deterministic measurable spatial function. Zero/one
assertions rotate for the prescribed countable angles. No spatial constancy or
simultaneous all-x equality is asserted (repairs C2,C3).
from: U8.4-birth, U8.4-variance, U8.4-tail, U8.4-rotation, L7.20. -/
def L8_2 (d : GermData Ω) (V : Set ℂ) (Θ : Set ℝ) : Prop :=
  (∀ Y : Ω → ℂ → ℝ, d.IsReading V Y →
    GermKernelConclusion d V Y ∧ DeterministicReading d.law V Y) ∧
  RotationNullTransport d Θ

/-- U8.4-birth, p.144. Shared fresh positive-birth disks have identical
integrated interior kernels after the FULL conditioning and cyclic rerooting.
The primitive fibre and JOINT projection/payload reroot identities are conclusions,
not hypotheses. Their application gives germ kernels and joint conditional means.
The parameters are the actual owner-supplied birth/chart data of this extraction.
from: P6.1, P5.16, E7.1, E7.2, P7.19, L7.22, L7.26. -/
def U8_4_birth {D E L Vout : Type} [MeasurableSpace L] [MeasurableSpace Vout]
    (d : GermData Ω) (b : FreshKernelComparison Ω D E L Vout) (V : Set ℂ) : Prop :=
  FreshBirthIdentity b ∧
  ∀ Y : Ω → ℂ → ℝ, d.IsReading V Y →
    GermKernelConclusion d V Y ∧
    ∃ m : Ω → ℂ → ℝ,
      SpatialConditionalMean d.law d.fieldSigma V Y m ∧ GermMeasurableMean d V m

/-- U8.4-variance, pp.144–145. General spatial variance theorem: conditional
pairwise uncorrelatedness away from the null diagonal and joint measurability
remove all bounded residual noise. No uncountable independence assumption.
from: X-Measure (conditional Fubini and Lebesgue differentiation). -/
def U8_4_variance : Prop :=
  ∀ (Ω : Type) [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : MeasurableSpace Ω) (V : Set ℂ) (Y m : Ω → ℂ → ℝ),
    letI : MeasurableSpace Ω := mΩ
    F ≤ mΩ → MeasurableSet V → Bornology.IsBounded V →
    Measurable (Function.uncurry Y) → (∃ M : ℝ, ∀ ω x, |Y ω x| ≤ M) →
    SpatialConditionalMean P F V Y m →
      ∀ᵐ p ∂P.prod (volume.restrict V), Y p.1 p.2 = m p.1 p.2

/-- U8.4-tail, p.145. The actual-height field-pair germ is trivial, and any
jointly measurable bounded function measurable from those germs is a deterministic
spatial function. This includes the critical and unpinned area-one classes through
the specified local law, rather than conditioning on a null total-area event.
from: U8.2-localclass, L7.27; X-Germ. -/
def U8_4_tail (d : GermData Ω) (V : Set ℂ) : Prop :=
  (∀ᵐ x ∂volume.restrict V, TrivialSigma d.law (d.fieldGerm x)) ∧
  ∀ m : Ω → ℂ → ℝ,
    Measurable (Function.uncurry m) → (∃ M : ℝ, ∀ ω x, |m ω x| ≤ M) →
    GermMeasurableMean d V m → DeterministicReading d.law V m

/-- Domination and quotient portion of U8.4-tail. The comparison is on ONE
fixed neighborhood and its decreasing sub-sigma fields; completions are retained.
from: X-Germ (reverse density martingale). -/
def U8_4_tail_domination : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (P Q : Measure Ω)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (F : ℕ → MeasurableSpace Ω), Antitone F →
    (∀ n, F n ≤ ‹MeasurableSpace Ω›) → Q ≪ P →
    TrivialSigma P (⨅ n, completedSigma P (F n)) →
    TrivialSigma Q (⨅ n, completedSigma Q (F n))

/-- U8.4-rotation, p.145. Null/conull intrinsic predicates transport under
fixed centered rotations in the unrestricted full-gauge class. The prototype
end cutoff is applied only afterwards. No numerical profile invariance is claimed.
from: U8.2-localclass, U8.2-conversion, L7.4, L7.26; X-Measure. -/
def U8_4_rotation (d : GermData Ω) (Θ : Set ℝ) : Prop :=
  Θ.Countable → RotationNullTransport d Θ

/-- General measure-class calculation used by the actual rotation statement.
from: X-Measure. -/
def U8_4_rotation_transport : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (r : Ω → Ω), Measurable r → S14.SameFieldClass (P.map r) P →
    ∀ A : Set Ω, MeasurableSet A →
      (P A = 0 ↔ P (r ⁻¹' A) = 0) ∧ (P A = 1 ↔ P (r ⁻¹' A) = 1)
end CriticalFK.S15
