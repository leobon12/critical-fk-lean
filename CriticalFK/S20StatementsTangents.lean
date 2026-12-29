import CriticalFK.S20DefsPassageData

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology Classical
namespace CriticalFK.S20

/-- U10.3.tip, p.181. An absolute number of adjacent Tutte portions per move,
attachment and chosen incident recursive root, including the final transition.
from: L10_3, L10_11. `read` is the actual S08 incidence-trace reader. The
statement does not bound primal cost or the length of a whole ring run. -/
def U10_3_tip (read : DiskPayload → List TipObservation) : Prop :=
  ∃ A : ℕ, ∀ D : DiskPayload, ∀ t ∈ read D,
    t.movePortions.length ≤ A ∧ t.rootPortions.length ≤ A ∧
    t.attachmentPortions.length ≤ A ∧
    t.finalTransitionIncluded = true ∧ t.rootIncidentToPinch = true

/-- L10.12 (extraction), pp.182–183. Joint extraction of all finitely many
bases and countably many annular windows; EReal offsets and compact extended
oscillations avoid false unrestricted real tightness.
from: U10_3_scales, U10_3_liftEntropy, L10_4, L5_10, RawJointUpperMass. -/
def L10_12_extraction {Ω : Type} [MeasurableSpace Ω]
    (S : TangentSystem Ω) : Prop :=
  RawAdmissible S.scales S.mainExperiment →
    (∀ n, Measurable (tangentReading S.scales S.mainExperiment n)) ∧
    ∀ φ : ℕ → ℕ, StrictMono φ → ∃ (ψ : ℕ → ℕ)
      (μ : Measure (Fin S.scales.moment → TangentRecord)),
      StrictMono ψ ∧ IsProbabilityMeasure μ ∧
      IsTypicalLimit S.scales S.mainExperiment (φ ∘ ψ) μ

/-- L10.12 (window laws), pp.182–183. On every bounded-position test, the
entire main record is absolutely continuous relative to smooth initial
positions and the two-sided raw Cauchy increments, Levy density du/(2u^2).
from: L10_4, L5_10, RawJointUpperMass, X-KL. The reference includes overlapping
window consistency; no independence between sampled bases is asserted. -/
def L10_12_absoluteContinuity {Ω : Type} [MeasurableSpace Ω]
    (S : TangentSystem Ω) : Prop :=
  ∀ j : ℕ, ∀ M > (0 : ℝ), mainWindowLaw S j M ≪ rawWindowReference j

/-- L10.12 (core/halves), pp.182–183. The jointly dilation-stationary limit
has a singular core or a continuous finite core; every finite half dips or is
strictly positive on all compact subintervals, including left states.
from: U10_3_scales, L10_12_absoluteContinuity, L10_12_stationarity, X-KL. -/
def L10_12_core {Ω : Type} [MeasurableSpace Ω] (S : TangentSystem Ω) : Prop :=
  IsProbabilityMeasure S.limitLaw ∧ ∀ᵐ x ∂S.limitLaw,
    (SingularCore x.main ∨ FiniteCore x.main) ∧
    (FiniteCore x.main → x.main.Coherent ∧
      (∀ j b a, x.main.offsets j b a ≠ ⊤ ∧ x.main.offsets j b a ≠ ⊥) ∧
      ∀ b, TangentDip x.main b ∨ TangentPositive x.main b)

/-- The shift identity is JOINT and includes deterministic space/time dilation;
stationarity of separate marginals alone would not imply a zero/infinite core.
from: U10_3_scales, typical-level averaging and the joint extraction. -/
def L10_12_stationarity {Ω : Type} [MeasurableSpace Ω] (S : TangentSystem Ω) : Prop :=
  (∃ φ : ℕ → ℕ, StrictMono φ ∧ S03.WeakLimit
    (fun n => (typicalLaw S.scales S.mainExperiment (φ n)).map
      (shiftedTangentReading S.scales S.mainExperiment (φ n))) S.shiftLaw) ∧
  S.shiftLaw.map (fun w h => w (h + 1)) = S.shiftLaw ∧
  (∀ a, S.shiftLaw.map (fun w => w 0 a) = S.limitLaw.map PassageObservation.main) ∧
  ∀ᵐ w ∂S.shiftLaw, ∀ a, DilationCoherent S.scales.shellRatio (fun h => w h a)

/-- L10.12, pp.182–183. Typical logarithmic tangent tests.
from: U10_3_scales, U10_3_liftEntropy, L10_4, L5_10; X-KL, X-LatticeStableLLT.
Repaired compact-position extraction, joint state copies, and no independent bases. -/
def L10_12 {Ω : Type} [MeasurableSpace Ω] (S : TangentSystem Ω) : Prop :=
  L10_12_extraction S ∧ L10_12_absoluteContinuity S ∧
    L10_12_stationarity S ∧ L10_12_core S

/-- U10.3.aperture, pp.183–184. A unique positive half selects an aperture
at infinite rescaled time; its exterior margin is zero or infinity. The
zero case gives distant near-links with tight wall tolerance.
from: L10_11, L10_12. No optional-stopping assertion for a last crossing. -/
def U10_3_aperture {Ω : Type} [MeasurableSpace Ω] (S : TangentSystem Ω) : Prop :=
  (∀ᵐ x ∂S.limitLaw, ExactlyOnePositive x.main →
    x.crossingDistance = ∞ ∧ (x.exteriorMargin = 0 ∨ Protected x) ∧
    x.transfer ≠ .none) ∧
  (∀ M ε : ℝ, 0 < M → 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop,
    S.limitLaw {x | ExactlyOnePositive x.main ∧ x.exteriorMargin = 0} ≤
      typicalLaw S.scales S.mainExperiment n (S.nearLinkEvent n M C) + ENNReal.ofReal ε)

/-- U10.3.interference, pp.184–185. An earlier helper either leaves the
long original arc available or consumes an endpoint at a ladder depth within
a finite local tolerance. Mere transmission into a child is not consumption.
from: U10_3_helpers, U10_3_aperture, L10_11, L10_12. -/
def U10_3_interference {Ω : Type} [MeasurableSpace Ω] (S : TangentSystem Ω) : Prop :=
  ∀ᵐ x ∂S.limitLaw, ExactlyOnePositive x.main → Protected x →
    x.transfer ≠ .initialWall →
    (x.accessible = true ∧ x.helperStartOffset = 0 ∧ x.helperStartPerimeter = ∞) ∨
    (x.earlierConsumption = true ∧ (∀ a, x.sourceDistances a = ∞) ∧ x.ladderError < ∞)

/-- U10.3.helperTangent, p.185. The accessible selected helper has the
forward raw-window comparison and singular/positive/two-dip alternatives;
on a finite core its actual executed duration diverges in tangent time.
from: U10_3_helpers, U10_3_interference, L10_12, L10_14; X-KL, X-LatticeStableLLT. -/
def U10_3_helperTangent {Ω : Type} [MeasurableSpace Ω] (S : TangentSystem Ω) : Prop :=
  (∀ j : ℕ, ∀ M > (0 : ℝ), helperWindowLaw S j M ≪ rawHelperWindowReference j) ∧
  ∀ᵐ x ∂S.limitLaw, x.accessible = true → Protected x →
    x.helperStartPerimeter = ∞ ∧ x.helperStartOffset = 0 ∧
    (SingularCore x.helper ∨
      FiniteCore x.helper ∧ x.helperExecutedTime = ∞ ∧
        ((∃ a, TangentPositive x.helper ⟨a, true⟩) ∨ HelperTwoDips x.helper))

/-- P10.13(A), p.185, proof p.196. Finite all-dip main configurations are
lifted-null. from: L10_12, U10_4_record, L10_14, L10_15, L10_16, U10_5_failure. -/
def P10_13_allDip {Ω : Type} [MeasurableSpace Ω] (S : TangentSystem Ω) : Prop :=
  MeasurableSet {x : PassageObservation | FourDips x.main} ∧
    S.limitLaw {x | FourDips x.main} = 0

/-- P10.13(B), p.185, proof p.196. Uncharged protected initial-wall or
accessible two-dip-helper configurations are lifted-null, in every orientation.
from: U10_3_aperture, U10_3_helperTangent, U10_4_record, L10_14, L10_15, L10_16,
U10_5_failure. This does not claim zero ordinary probability. -/
def P10_13_protected {Ω : Type} [MeasurableSpace Ω] (S : TangentSystem Ω) : Prop :=
  MeasurableSet {x : PassageObservation | UnchargedProtected x} ∧
    S.limitLaw {x | UnchargedProtected x} = 0

/-- P10.13, p.185;196. Both finite passage exclusions under the same joint lift.
from: L10_12, U10_3_aperture, U10_3_helperTangent, U10_4_record, L10_14,
L10_15, L10_16, U10_5_failure. -/
def P10_13 {Ω : Type} [MeasurableSpace Ω] (S : TangentSystem Ω) : Prop :=
  P10_13_allDip S ∧ P10_13_protected S

end CriticalFK.S20
