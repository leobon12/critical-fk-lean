import CriticalFK.S07DefsPresentations

/-! Named proof obligations; no proposition in this file is assumed or proved.
The imported F04 files are definitions only, not its placeholder theorems. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.S07

/-- L5.1a, p.52: the symmetric PV generator kills S⁻² and gives drift ≤−2.
from: X-Levy; F04's analytic generator calculations. -/
def L5_1a : Prop :=
  (∀ l : ℝ, 0 < l → l < 1 →
    F04.HasKilledSideGenerator 2 l (F04.harmonicSideValue l) ∧
    F04.HasKilledSideGenerator 1 l (F04.driftSideValue l)) ∧
  (∀ x y : ℝ, 0 < x → 0 < y →
    F04.HasCornerGenerator 2 x y 0 ∧
    F04.HasCornerGenerator 1 x y (-(1 / (2 * x * y))) ∧
    -(x + y) ^ 2 / (2 * x * y) ≤ -2)

/-- Additional construction obligation: a raw pair exists with the prescribed
normalization, and its law is unique. from: X-Levy, F04.raw_cauchy_exists. -/
def RawCauchy_exists_unique : Prop :=
  ∃! P : Measure RawPath, IsRawCauchyLaw P

/-- The substantive stochastic part of L5.1, separated for its glue theorem.
Includes positive left limits and absence of simultaneous jumps for D5.2.
from: L5_1a, X-Levy (stopped extension, point polarity and compensation). -/
def CornerLifetime_for_raw : Prop :=
  ∀ P : Measure RawPath, IsRawCauchyLaw P →
  ∀ z ∈ F04.positiveQuadrant, ∃ Q : Measure CornerPath,
    IsCornerTransform P z Q ∧ (∀ᵐ v ∂Q, CornerRegular v) ∧
    (∫⁻ v, v.1 ∂Q) ≤ ENNReal.ofReal ((z.1 + z.2) / 2) ∧
    ∀ Q', IsCornerTransform P z Q' → Q' = Q

/-- L5.1, p.52: the full corner law has unit mass, finite lifetime, corner
limit and E[T]≤(x+y)/2. Survival restrictions are NOT asserted to have mass one.
from: L5_1a, RawCauchy_exists_unique, CornerLifetime_for_raw. -/
def L5_1 : Prop :=
  IsRawCauchyLaw rawCauchyLaw ∧ ∀ z ∈ F04.positiveQuadrant,
    IsCornerTransform rawCauchyLaw z (cornerLaw z) ∧
    (∀ᵐ v ∂cornerLaw z, CornerRegular v) ∧
    (∫⁻ v, v.1 ∂cornerLaw z) ≤ ENNReal.ofReal ((z.1 + z.2) / 2)

/-- A jointly measurable version of the corner kernel, needed for fresh split
averaging and measurable disk disintegration. from: X-Levy, L5_1. -/
def CornerKernel_measurable : Prop :=
  Measurable (fun z : F04.positiveQuadrant => cornerLaw z.val)

/-- D5.2, pp.52–53: measurable completed excursions and the generated contact
relation. Positivity concerns interior contour times; both ends are zero.
The canonical duration choice makes the random contour unambiguous.
from: L5_1, measurable càdlàg jump enumeration and completed-graph topology. -/
def ContourConstruction : Prop :=
  IsJumpEnumeration jumpEnumeration ∧
  (∀ a, Measurable (fun v : CornerPath => contourEnd v a)) ∧
  (∀ a, Measurable (fun p : CornerPath × ℝ => contourHeight p.1 a p.2)) ∧
  ∀ v, CornerRegular v → ∀ a,
    1 < contourEnd v a ∧
    ContinuousOn (contourHeight v a) (Icc 0 (contourEnd v a)) ∧
    contourHeight v a 0 = 0 ∧ contourHeight v a (contourEnd v a) = 0 ∧
    (∀ u ∈ Ioo 0 (contourEnd v a), 0 < contourHeight v a u) ∧
    (∀ t : ℝ≥0, 0 < t → (t : ℝ≥0∞) < v.1 →
      contourHeight v a (contourBefore v a t) = sideLeft v a t ∧
      contourHeight v a (contourAfter v a t) = sidePath v a t) ∧
    (∀ u w : Occurrence v, DirectLink v u w → Contact v u w)

/-- The direct side relation is closed, noncrossing and an equivalence on
one side. This does NOT assert closedness after cross-side transitive gluing.
from: D5_2, elementary interval minima. -/
def DirectRelation_closed : Prop :=
  ∀ v, CornerRegular v → ∀ a,
    let R := fun u w : Icc (0 : ℝ) (contourEnd v a) =>
      contourHeight v a u = contourHeight v a w ∧
      ∀ r ∈ Icc (min u.val w.val) (max u.val w.val),
        contourHeight v a u ≤ contourHeight v a r
    Equivalence R ∧ IsClosed {p : (Icc (0 : ℝ) (contourEnd v a)) × (Icc (0 : ℝ) (contourEnd v a)) | R p.1 p.2} ∧
    ∀ u₁ u₂ u₃ u₄, u₁ < u₂ → u₂ < u₃ → u₃ < u₄ →
      R u₁ u₃ → R u₂ u₄ → R u₁ u₂

/-- D5.2, pp.52–53: measurable completed contours, direct contacts, and
invariance of all height/order labels under positive summable traversal times.
from: L5_1, ContourConstruction, completed-graph order-homeomorphism lemma. -/
def D5_2 : Prop := ContourConstruction ∧ DurationIndependence

end CriticalFK.S07
