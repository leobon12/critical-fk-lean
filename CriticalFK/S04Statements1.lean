import CriticalFK.S04DefsMarks

/-! Section 4.1 contracts. No statement in this file is assumed as a
hypothesis of another. Dependency names below are proof-planning metadata. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc
open scoped ENNReal Classical

namespace CriticalFK.S04

/-- U4.1-units, p.34: the ordinary positive-perimeter disk has the stated
inverse-Gamma area law in a unique deterministic boundary unit.
Repair: require positive perimeter; do not assume an endpoint limit of bγ.
from: X-AG-area; MoT constant-shift covariance. -/
def U4_1_units : Prop :=
  ∀ γ : ℝ, Subcritical γ →
    (∃! b : ℝ, BoundaryScaleSpec γ b) ∧
    BoundaryScaleSpec γ (boundaryScaleBelow γ) ∧
    ∀ s : ℝ, 0 < s →
      IsProbabilityMeasure (diskAreaLaw (shape γ) s) ∧
      diskAreaLaw (shape γ) s =
        (gammaMeasure (shape γ) 1).map (fun e => s ^ 2 / e) ∧
      initialAreaLaw γ (s / boundaryScaleBelow γ) = diskAreaLaw (shape γ) s

/-- U4.1-strip-law, p.34: maximum-centered weight-two disks are the explicit
perimeter-power tilt and constant shift of the independent radial/lateral
sample. The disintegration is a Borel version at EVERY positive perimeter.
from: L2.3, E2.3, X-DMS-disk, X-DMS-excursion. -/
def U4_1_strip_law : Prop :=
  ∀ γ : ℝ, Subcritical γ →
    Measurable (stripShape γ) ∧ Measurable (initialPerimeter γ) ∧
    (∀ᵐ ω ∂stripNoiseLaw, 0 < initialPerimeter γ ω ∧ initialPerimeter γ ω < ⊤) ∧
    (0 < perimeterMoment γ ∧ perimeterMoment γ < ⊤) ∧
    IsProbabilityMeasure (diskTilt γ) ∧
    Measurable (fun ℓ : Ioi (0 : ℝ) => initialDiskLaw γ ℓ) ∧
    ∀ ℓ : ℝ, 0 < ℓ →
      Measurable (initialDiskField γ ℓ) ∧ IsProbabilityMeasure (initialDiskLaw γ ℓ) ∧
      initialDiskLaw γ ℓ = ordinaryDiskStrip γ (gap γ * ℓ) ∧
      (∀ᵐ h ∂initialDiskLaw γ ℓ, stripBoundaryBelow γ h univ = ENNReal.ofReal ℓ)

/-- The deterministic inverse-CDF step is deliberately general: it is not
restricted to quantum disks. It includes continuity under weak convergence
and the exact law of the length coordinate. Joint measurability of the label
is for FINITE measures (false for infinite ones), and the uniform coordinate is
the relative length `lengthTurn`, not the angle `turn`. -/
def LengthCoordinates : Prop :=
  (Measurable (fun p : FiniteMeasure ℂ × ℂ × ℝ => boundaryLabel (p.1 : Measure ℂ) p.2.1 p.2.2)) ∧
  ∀ ν : Measure ℂ, ∀ s : ℝ, 0 < s → CircleLength ν s →
    ∀ x ∈ boundaryCircle,
      Continuous (boundaryLabel ν x) ∧
      (∀ t : ℝ, boundaryLabel ν x t ∈ boundaryCircle) ∧
      (∀ t : ℝ, boundaryLabel ν x (t + 1) = boundaryLabel ν x t) ∧
      (∀ t ∈ Ioo (0 : ℝ) 1, ν (initialArc x (turn x (boundaryLabel ν x t))) =
        ENNReal.ofReal (t * s)) ∧
      (lengthProbability ν).map (lengthTurn ν x) = volume.restrict (Ioo (0 : ℝ) 1) ∧
      (volume.restrict (Ioo (0 : ℝ) 1)).map (boundaryLabel ν x) = lengthProbability ν ∧
      ∀ (νn : ℕ → FiniteMeasure ℂ),
        (∀ n, CircleLength (νn n) s) →
        Tendsto νn atTop (𝓝 (finiteVersion ν)) →
        TendstoUniformlyOn (fun n t => boundaryLabel (νn n) x t)
          (boundaryLabel ν x) atTop (Icc (0 : ℝ) 1)

/-- U4.1-marking, p.34: the two ordinary ends are iid length samples given
the unmarked disk. The relative LENGTH split is independent uniform; every prescribed
split uses the inverse-CDF version and preserves the once-marked law.
from: U4.1-strip-law, X-DMS-marks; deterministic length coordinates. -/
def U4_1_marking : Prop :=
  LengthCoordinates ∧ ∀ γ : ℝ, Subcritical γ → ∀ s : ℝ, 0 < s →
    MarkingIdentity γ s ∧
    (∀ᵐ d ∂diskLaw γ s, CircleLength d.2.2 s) ∧
    splitLaw γ s = (sampledRootLaw γ s).prod (volume.restrict (Ioo (0 : ℝ) 1)) ∧
    (∀ t ∈ Ioo (0 : ℝ) 1,
      (prescribedTargetLaw γ s t).map Prod.fst = sampledRootLaw γ s ∧
      (auxiliaryMarkLaw γ s t).map Prod.fst = prescribedTargetLaw γ s t) ∧
    (sampledRootLaw γ s).bind (fun p =>
      (lengthProbability p.1.2.2).map (fun y => (p, y))) =
      (volume.restrict (Ioo (0 : ℝ) 1)).bind (prescribedTargetLaw γ s)

end CriticalFK.S04
