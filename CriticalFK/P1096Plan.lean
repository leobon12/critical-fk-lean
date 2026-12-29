import CriticalFK.P1096Geometry
import CriticalFK.P1096Fibre

/-! Outline of the fresh-parent reduction. The three analytic tasks concern
different assertions: measurable geometry, the marginal, and the record. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1096
open S10 P801 P1020

/-- Remove contained cells with P1096.not_contained_of_star and use
P1096.exists_positive_badEvent to select
countably many addresses/lifts and one sign. Recover the aligned height
from BoundaryTraceOn, so the success event is measurable in the completed
intersection record. Code the field, mean and geometry in standard Borel
spaces and retain the unconditional root field law. -/
def Gap1 : Prop := S43.U6_1a → JointLocality → BoundaryComparison →
  ¬ CrosscutExclusion → ∃ X : ParentSample, 0 < X.P X.G

/-- Given the canonical addressed parent state, its restricted field has
the constant-boundary GFF law, conditional only on that state (including
the active bit). Iterate P202.fibre_cell and P38SubtreeLaw, then use
uniqueness of disintegration. P1096.ParentSample.ae_active_of_positive
handles active-parent selection; ae_bounded_of_positive and
ae_measurable_restriction are already proved in P1096Fibre. The kernel
is not conditioned on success. -/
def Gap2 : Prop := S43.U6_1a → ∀ X : ParentSample,
  ∀ᵐ x ∂X.P, 0 < X.law x X.G →
    (X.law x).map (fun y => restrictField (X.parent x).1.1 (X.h y)) =
      gffLaw (X.parent x).1.1 (fun _ => (X.parent x).1.2)

/-- Disintegrate FullRecordOn on a standard Borel carrier at the
record-measurable parent code. Use a countable generator for the record
and distGen for simultaneous characters, then extend to all tests. Freeze
the parent on its fibre. Restrict the mean and boundary sleeves to it;
all samplewise geometry transfers on this same carrier. -/
def Gap3 : Prop := ∀ X : ParentSample, ∀ᵐ x ∂X.P, FibreIntersection X x

theorem Gap1_plan (h1 : Gap1) (h2 : Gap2) (h3 : Gap3) :
    P1020.Gap1 := by
  intro hF hj hb hn
  obtain ⟨X, hX⟩ := h1 hF hj hb hn
  have ha : ∀ᵐ x ∂X.P,
      FibreIntersection X x ∧
      Measurable (fun y => restrictField (X.parent x).1.1 (X.h y)) ∧
      (0 < X.law x X.G →
        S43.BoundedDisk (X.parent x).1.1 ∧
        (X.law x).map (fun y => restrictField (X.parent x).1.1 (X.h y)) =
          gffLaw (X.parent x).1.1 (fun _ => (X.parent x).1.2)) := by
    filter_upwards [h3 X, X.ae_measurable_restriction,
      X.ae_bounded_of_positive hF, h2 hF X] with x hr hm hb hl
    exact ⟨hr, hm.1, fun hp => ⟨hb hp, hl hp⟩⟩
  obtain ⟨x, hx, hp⟩ := X.positive_fibre hX _ ha
  obtain ⟨hU, hl⟩ := hx.2.2 hp
  let D : DiskSample := {
    Ω := X.Ω, P := X.law x, probability := inferInstance,
    U := (X.parent x).1.1, bounded := hU, c := (X.parent x).1.2,
    h := fun y => restrictField (X.parent x).1.1 (X.h y),
    measurable_h := hx.2.1, law_h := hl }
  let M : MarkedIntersection D := {
    record := X.record, G := X.G, E := X.E, e := X.e,
    g := fun y => restrictField (X.parent x).1.1 (X.g y),
    v := X.v, σ := X.σ, sign := X.sign,
    measurable_E := X.measurable_E, measurable_e := X.measurable_e,
    full := hx.1.full, mean := hx.1.mean, bounds := hx.1.bounds,
    trace := hx.1.trace, arc := hx.1.arc, not_contained := hx.1.not_contained }
  exact ⟨D, M, hp⟩

#print axioms Gap1_plan

end CriticalFK.P1096
