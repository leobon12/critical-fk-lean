import CriticalFK.P719PlanDefs
import CriticalFK.P719Shift

/-! A reduction of P626.Gap1 into independent law, geometry,
measurability, and quantitative exhaustion tasks. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint MoT
open scoped ENNReal Classical

namespace CriticalFK.P719
open S49 ST3

/-- Joint one-round laws, including the loops, with no hole or outside law.
Use P607.E2_marks_of (P607Marks), Reads.law and measurable loop pullback;
use P610.E2_free_of (P610), P607.normalized_prescribed (P607Integrals),
and P467.levs/av for the cell law and null perimeter sets. The proposed
interface is the relevant part of P615.RoundLaw, with explicit avoidance
of null perimeter sets. -/
def Gap1 : Prop := S41.C1 → S41.C2 →
  ∀ R : Reader, Reads R → RoundLaw R

/-- One-round loop geometry and positive-area finite-depth truncation.
Use Reads.split/inside, P611.next_bead/cell_next (P611Nodes),
P468.cell_charted (P468Nodes), P626.inner_area_map (P626Area), and
GoodFields.cells (P719Good). Even boundaries give the specified good
presentation; other loops lift through the composed cell chart.
Use P613.depth_ne_top (P613Depth) for depth. No repeated-round estimate is
part of this task. -/
def Gap2 : Prop := S41.C1 → S41.C2 → E1_marks →
  ∀ R : Reader, Reads R → ∀ G : Set HField, GoodFields G →
    CoreGeometry ∧ Propagates R (Presentation G)

/-- Quantitative exhaustion, independently assuming one-round inputs.
Induct on loop depth. Even-cell failures disappear by the lower-depth
induction hypothesis and RoundLaw.cells. For odd cells, use E1_marks to
bound area-truncated failures by (b/a)*l^2, then iterate E2_success to
obtain (1-q)^k*(b/a)*l^2. Use null_lengths for exceptional perimeters,
then countable area cutoffs, CoreGeometry, and constant-shift scaling.
No new exploration coupling or chart geometry belongs here. -/
def Gap3 : Prop := E2_reach → E2_success → E1_marks →
  ∀ (R : Reader) (P : PField → Loop → Prop),
    RoundLaw R → CoreGeometry → Propagates R P → FailureRegular P →
      P626.DiskAE P

/-- Code good presentations and their failure events, separately from
all exploration probability estimates. G is Borel; code holomorphic
charts by continuous functions on the closed disk, with countable
holomorphic/injective/surjective tests and equality on countable field
tests. Presentation is analytic and a countable loop enumeration makes
failure coanalytic, hence completion-measurable for every SFinite law.
Use MoT.S26TR11.null_bad for projections and Presentation.shift_iff
(P719Shift) for the already proved covariance. -/
def Gap4 : Prop := ∀ G : Set HField, GoodFields G →
  FailureRegular (Presentation G)

theorem Gap1_plan (g1 : Gap1) (g2 : Gap2) (g3 : Gap3) (g4 : Gap4) :
    CriticalFK.P626.Gap1 := by
  intro c1 c2 loops reach success marks
  obtain ⟨R, hR⟩ := loops
  obtain ⟨G, hG⟩ := exists_goodFields
  obtain ⟨hgeo, hprop⟩ := g2 c1 c2 marks R hR G hG
  have hp := g3 reach success marks R (Presentation G)
    (g1 c1 c2 R hR) hgeo hprop (g4 G hG)
  intro l hl
  filter_upwards [hp l hl] with y hy
  intro i hs hsub h0
  exact Presentation.inner hG (hy i hs hsub h0)

end CriticalFK.P719

#print axioms CriticalFK.P719.Gap1_plan
