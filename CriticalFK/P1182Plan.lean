import CriticalFK.P1182Pole
import CriticalFK.P1182Limit
import CriticalFK.P1017Plan
import CriticalFK.P1022Outline

/-! P1182: a shorter plan for `P1017.Gap2` (instead of the seven pieces of P1070Plan).
No Palm conditioning, no intersection record, nothing from the plan P1081. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1182
open S10 P801 P1022

/-- `P1022.RetainedFieldCouplings` with one parity for each of the two disks. -/
def CrossCouplings : Prop :=
  ∀ (p q : Bool) (n : ℕ) (ε : ℝ), 0 < ε → ∃ N : ℕ, n < N ∧
    ∀ R T : ℕ, N ≤ R → N ≤ T → ∀ e f : Bool,
    ∃ P : Measure (DiskPair R T), ∃ flags : MeasurableSpace (DiskPair R T),
    ∃ G : Set (DiskPair R T),
      @AdmissiblePair _ (MeasurableSpace.comap Prod.fst inferInstance)
        (MeasurableSpace.comap Prod.snd inferInstance) flags (by exact Prod.instMeasurableSpace)
        P (P203.fieldBall R) (P203.fieldBall T) (P203.fieldBall n)
        (P203.diskBoundary p e) (P203.diskBoundary q f) Prod.fst Prod.snd
        (fun x => diskHierarchy (P203.fieldBall R) (P203.diskBoundary p e) x.1)
        (fun x => diskHierarchy (P203.fieldBall T) (P203.diskBoundary q f) x.2) G ∧
      P Gᶜ ≤ ENNReal.ofReal ε

/-- Retained couplings of two large disk fields of ANY two parities: `P1022.Gap1` with a second
parity. PROVED in P1182Cross.lean (`Gap1_of`), by the proof of P1092 and P1220-P1222 with two
arbitrary boundary constants. -/
def Gap1 : Prop := S43.U6_1a → CrossCouplings

/-- Transfer from two disks to the sphere, for sides without the pole. Fix `n`. By
`P1069.Gap1_of` and P208Sampling (`measurable_representative_of_conditional_pairs`) the walls of
`walls p J` inside `fieldBall n` are, up to `SameWall`, a measurable function `F p` of
`localField (fieldBall n) J` (pass to `P209.canon` marks and to the counting measure). By
`SelectedLimit` the disk of radius R has `F p (field)` as its walls there, off probability ε, for
both phases. Take `CrossCouplings`: on G the two local fields agree, so both disk systems are read
from ONE local field, whose law is ε-close to the one of `J`. `BoundaryComparison` (TreeStar) and
`CrosscutExclusion` hold a.s. on G for the nodes in `fieldBall n`; real heights are read by the
sleeve traces (P38BoundaryHeight, P205.trace_unique) up to one shift. The bad set in the local
field then has outer measure at most a multiple of ε (measurable null hulls on the disk side; no
measurability of the bad set is needed), so it is null; then all n. -/
def Gap2 : Prop :=
  S43.U6_1a → S10.U6_1b → S10.U6_1h → S10.U6_1c_removal → JointLocality → BoundaryComparison →
  CrosscutExclusion → UniversalGibbs → CrossCouplings → SelectedLimit →
  ∀ p q : Bool, ∀ᵐ J ∂auxiliaryLaw, BoundedComparison J.rep (walls p J) (walls q J)

/-- The next larger wall. PROVED in P1182Parents.lean (`Gap3_of`): a bounded carpet leaves the
pole in one child Y, Y is a parent (`P1139.child_is_parent`), and its outer mean is the mean of
the side (`P1089.outer_deep`). -/
def Gap3 : Prop :=
  S43.U6_1a → S10.U6_1b → S10.U6_1h → UniversalGibbs →
  ∀ p : Bool, ∀ᵐ J ∂auxiliaryLaw,
    (∀ W, Occurs (walls p J) W → pole ∉ W.loop.trace) ∧ Parents J.rep (walls p J)

theorem comparison_plan (g2 : Gap2) (g3 : Gap3) (hcc : CrossCouplings) (hl : SelectedLimit)
    (hF : S43.U6_1a) (hb : S10.U6_1b) (hh : S10.U6_1h) (hR : S10.U6_1c_removal)
    (hj : JointLocality) (hc : BoundaryComparison) (hx : CrosscutExclusion)
    (hg : UniversalGibbs) : ∀ᵐ J ∂auxiliaryLaw, ∀ p q : Bool,
      CellComparison univ J.rep J.rep (walls p J) (walls q J) 0 := by
  have h2 := ae_all_iff.2 fun p => ae_all_iff.2 (g2 hF hb hh hR hj hc hx hg hcc hl p)
  filter_upwards [h2, ae_all_iff.2 (g3 hF hb hh hg),
    ae_all_iff.2 (P1017.selected_hierarchy_rep hb hh hg), P208.P6_1_validity_of hh]
    with J h2 h3 hs hv p q
  exact P1070.cellComparison_of (hs p) (hs q)
    (star_all (hv p) (hv q) (h3 p).1 (h3 q).1 (h2 p q) (h2 q p) (h3 p).2 (h3 q).2)
    (cross_all (hv p) (hv q) (h3 p).1 (h3 q).1 (h2 p q) (h2 q p) (h3 p).2 (h3 q).2)

/-- `P1017.Gap2` from three pieces, STAR, pieces of the main plan P801, and two named earlier
statements. -/
theorem Gap2_plan (g1 : Gap1) (g2 : Gap2) (g3 : Gap3)
    (hs : P1014.Gap1) (h6 : P801.Gap6) (h7 : P801.Gap7) (h8 : P801.Gap8) (h9 : P801.Gap9)
    (hM : S43.WholePlaneMobius) (hD : S10.U6_1c_disk)
    (hA : ∀ p Q, P203.PreliminaryCoupling43 p Q → PreliminaryCoupling p Q) :
    P1017.Gap2 := by
  intro hF hb hh hR hj hc hx hg
  have h4 : P801.Gap4 := P803.Coalesce_of
  have hd := h7 hF hj hc h4
  have hW : S43.WholePlane := wholePlane_of_limit hF (h8 hF hd)
  have hl := selectedLimit_of hb hh hg (gap12_of_star hs hF hW hj hc h4 hx hd) h6
    (limitWitness_of hA hF hM hD hR hj hc hx h6 hd h8 h9)
  filter_upwards [comparison_plan g2 g3 (g1 hF) hl hF hb hh hR hj hc hx hg] with J hJ
  exact ⟨hJ false true, hJ true false⟩

end CriticalFK.P1182
