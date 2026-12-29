import CriticalFK.S10DefsRegularity

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal
namespace CriticalFK.S10

/-- U6.1b, p. 87. The signed hierarchy reconstructs one compatible scalar
field; each oriented counting-Palm loop has independent constant-data side
fields. This is the preliminary coupling, before wall determination.
from: D6.1a, U6.1a, U6_1c_disk, U6_1c_removal;
X-KW-Sphere, X-SSW-Radii. -/
def U6_1b : Prop := ∀ p : Bool,
  PreliminaryCoupling p (preliminaryLaw p) ∧
  IsWallKernel p (wallKernel p) ∧ IsMarkovKernel (wallKernel p) ∧
  IsLoopIntensity p (loopIntensity p) ∧ IsSFiniteKernel (loopIntensity p) ∧
  ∃ reconstruct : WallSystem → AuxiliaryField, Measurable reconstruct ∧
    ∀ᵐ x ∂preliminaryLaw p, reconstruct x.2 = x.1

/-- U6.1c, pp. 87,90. Finite-layer carpets have a positive neighborhood-volume
exponent, fields have UNIFORM negative-regularity seminorms, and such a carpet
cannot support a difference distribution. The final clause remains a general
deterministic theorem. from: U6.1a; X-SSW-Radii, X-ASW-BTLS. -/
def U6_1c_disk : Prop :=
  ∀ U : Window, IsDirichletDomain U → ∀ c : ℝ,
    ∀ᵐ h ∂gffLaw U (fun _ => c), NegativeRegularity h ∧
      ∀ n : ℕ, SmallCarpet U (fullCarpet n U c h)

/-- U6.1c loop clause, p. 90. The loop-Palm exhaustion inherits the uniform
regularity and small-carpet estimates. from: U6_1b, U6_1c_disk.
Only the disk and deterministic clauses are used in constructing U6.1b. -/
def U6_1c_loops : Prop :=
  ∀ p : Bool, ∀ᵐ x ∂wallCampbell (preliminaryLaw p),
    NegativeRegularity (liftAtWall x.1.1 x.2) ∧
      SmallCarpet ⊤ (pt ⁻¹' x.2.loop.trace)

/-- U6.1c deterministic clause, pp. 87,90. A thin closed set supports no
distribution in all the stated negative regularity classes. from: none. -/
def U6_1c_removal : Prop :=
  ∀ (U : Window) (A : Set ℂ), IsClosed A → SmallCarpet U A →
    ∀ h k : Fld U, NegativeRegularity h → NegativeRegularity k →
      AgreeOff A h k → h = k

/-- U6.1c, pp. 87,90. The three clauses are scheduled separately to avoid
a circular dependency through the preliminary sphere construction.
from: U6_1c_disk, U6_1c_loops, U6_1c_removal. -/
def U6_1c : Prop := U6_1c_disk ∧ U6_1c_loops ∧ U6_1c_removal

/-- U6.1d, p. 88. Strict ordered pairs have half the squared diffuse content;
the weight 2/M² removes the marking bias. The algebra is stated for arbitrary
measures; the last clause supplies the actual arc-content exhaustion.
from: U6.1b; X-ACSW-Intensity, X-Zhan-Loop. -/
def U6_1d : Prop :=
  (∀ ν : Measure ℝ, IsFiniteMeasure ν → NoAtoms ν →
    orderedMarkMass ν = (ν univ) ^ 2 / 2) ∧
  (∀ (X : Type) [MeasurableSpace X] (μ : Measure X) (m : X → ℝ≥0∞),
    Measurable m → (∀ᵐ x ∂μ, 0 < m x ∧ m x < ∞) →
      (μ.withDensity (fun x => m x ^ 2 / 2)).withDensity
        (fun x => 2 / m x ^ 2) = μ) ∧
  (∀ p : Bool, ∀ B : Window, Bornology.IsBounded (points B) →
    (∀ᵐ x ∂arcCampbell p B,
      0 < arcContent x.2.arc ∧ ContentMeasure x.2.arc (contentMeasure x.2.arc) ∧
      IsFiniteMeasure (contentMeasure x.2.arc) ∧ NoAtoms (contentMeasure x.2.arc) ∧
      contentMeasure x.2.arc univ = ENNReal.ofReal (arcContent x.2.arc)) ∧
    ∀ m : ℕ, 1 ≤ m →
      arcCampbell p B {x | 1 / (m : ℝ) ≤ arcContent x.2.arc} < ∞)

/-- U6.1e, p. 89. A constant-data side field on a compact enlarged collar has
a bounded density relative to the ordinary whole-plane field class. The finite
bound depends on the geometry and is uniform in the constant modulo 4λ.
from: L6.2. Repair: equivalence alone is not substituted for a bounded density. -/
def U6_1e : Prop :=
  ∀ U V V' : Window, LQGMetric.ZBAdmissible U →
    IsCompact (closure (points V')) → closure (points V') ⊆ points U →
    closure (points V) ⊆ points V' →
    ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ c : ℝ,
      ∃ q : LocalAuxiliaryField V → ℝ≥0∞, Measurable q ∧
        ((gffLaw U (fun _ => c)).map (fun h =>
          reduceField commonPeriod (restrictField V h))) =
            (auxiliaryLaw.map (localField V)).withDensity q ∧
        ∀ᵐ J ∂auxiliaryLaw.map (localField V), q J ≤ C

end CriticalFK.S10
