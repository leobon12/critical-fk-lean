import CriticalFK.P626PlanAssembly

/-! Independent tasks left in the proof of E2_hole. No gap refers to another
gap constant. Interfaces used as premises are defined in P626PlanDefs. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint MoT
open scoped ENNReal Classical

namespace CriticalFK.P626
open S49 ST3

/-- Finite exposure of every surrounding loop, with one good disk presentation.
Restart the active quantum-cut tree, using E2_success and the E1_marks area
bound on area-truncated events. Use P610.E2_free_of (P610), cells_inherit
(P626Restart), cells_G0 and cells_fullBoundary (P626CellLength, P626Boundary).
Iterate inside even cells for deeper loops; do not use E2_deep or raw P25
completion cuts. -/
def Gap1 : Prop :=
  S41.C1 → S41.C2 → E2_loops → E2_reach → E2_success → E1_marks →
    DiskAE InnerPresentation

/-- Convert a single good half-plane presentation to all normalized inner charts.
Use fit_rooted_circle/perim (P626CellLength), boundaryGood_collar
(P626Weyl), critical_boundary_full_moved (P468State), and
P612.inner_chart_unique; reroot by disk rotations before applying covariance.
This is deterministic and uses neither exploration nor any outside length. -/
def Gap2 : Prop :=
  ∀ (h : PField) (L : Loop), L.IsSimple →
    L.trace ⊆ pt '' points pWin → S08.surroundsZero L →
      InnerPresentation h L → InnerRegular h L

/-- Match the two actual boundary measures away from the contact set.
Work on the full tree event from C1/C2, using Weldable2.inner/outer and
contact_ray/contact_seam (S41DefsWeld), P291.cg_chart (P291Good),
and P291Piece.crit_local. Exhaust the repeated rounds as for E2_success.
Only inner nullness is claimed; outside convergence is an explicit premise.
Never assume the contact set consists of two points. -/
def Gap3 : Prop :=
  S41.C1 → S41.C2 → E2_loops → E2_reach → E2_success → E1_marks →
    DiskAE DiskContacts

/-- Transfer inner boundary regularity to the inversion-invariant reference law.
Localize to compact collars and use E1_loops for CLE coupling; compare the
independent fields locally modulo continuous radial/harmonic additions.
Use boundaryGood_add_iff, circleLength_weight (P626Weyl), the half/whole
lateral decomposition in P616Sum, and ae_of_approximate_tests (P626Transfer).
All surrounding loops, not fixed depth, must be retained. -/
def Gap4 : Prop :=
  E1_loops → DiskAE InnerRegular → PlaneAE InnerRegular

/-- Transfer the conditional off-contact comparison to the reference law.
Use compact collar localization and E1_loops as in the independent inner
transfer, but transport the two measures with their SAME positive density.
Use chart_length_add and map_density (P626Weyl); preserve inner nullness
and restricted-measure equality. No equality of totals is an input. -/
def Gap5 : Prop :=
  E1_loops → PlaneAE PlaneOuterRegular → DiskAE DiskContacts → PlaneAE PlaneContacts

/-- Return physical boundary-measure equality from the reference law to disks.
Use local absolute continuity/conditional nested-CLE domain Markov laws,
and simultaneous collar covariance P291.cg_chart (P291Good). The forward
TV limit alone is NOT a proof of this reverse implication. Use
chart_length_add (P626Weyl) to transport equal measures, not merely totals.
E3_transfer and E3_product are forbidden inputs. -/
def Gap6 : Prop :=
  E1_loops → PlaneAE InnerRegular → PlaneAE PlaneOuterRegular →
    PlaneAE PlaneLengthsEqual → DiskAE DiskLengthsEqual

/-- Validate the chosen whole-plane law before using WholePlaneMobius.
Use the actual S43 construction and P606.wholeP_spec_of (P606Names);
P38.s43_wholePlane_assembly (P38S43WholeAssembly) is an assembly, not an
existence theorem without its premises. This is the upstream law-validity
interface only, independent of every field/length task above. Estimated
20–80 lines once P38's WholePlane proof is available; never infer a witness from epsilon. -/
def Gap7 : Prop := S43.IsWholePlaneNestedCLE4 wholeP

/-- Geometry of the disk collection on one full event: simplicity and compact
containment of every surrounding trace in the punctured disk.
Use Reads.split/inside/law (S49DefsTree), or the validated S43 nested law
and P38.s43_disk_witness (P38S43Readout). Surrounding zero itself
excludes hitting zero. No field or length fact is involved. -/
def Gap8 : Prop :=
  E2_loops → ∀ᵐ Γ ∂nest,
    (∀ i : Occurrence Γ, (occurrenceLoop i).IsSimple) ∧
    ∀ i : Occurrence Γ, S08.surroundsZero (occurrenceLoop i) →
      (occurrenceLoop i).trace ⊆ pt '' points pWin

theorem E2_hole_plan
    (g1 : Gap1) (g2 : Gap2) (g3 : Gap3) (g4 : Gap4)
    (g5 : Gap5) (g6 : Gap6) (g7 : Gap7) (g8 : Gap8)
    (c1 : S41.C1) (c2 : S41.C2) (loops : E2_loops)
    (reach : E2_reach) (success : E2_success) (marks : E1_marks)
    (limit : E1_loops) (mobius : S43.WholePlaneMobius) : S49.E2_hole := by
  have hi : DiskAE InnerRegular := by
    intro l hl
    filter_upwards [g1 c1 c2 loops reach success marks l hl] with x hx
    intro i hs hsub h0
    exact g2 x.1 (occurrenceLoop i) hs hsub h0 (hx i hs hsub h0)
  have hpi := g4 limit hi
  have hpo : PlaneAE PlaneOuterRegular :=
    ae_outer_property_of_inner mobius g7 hpi
  have hpc := g5 limit hpo (g3 c1 c2 loops reach success marks)
  have hpe := plane_equal_of_contacts mobius g7 hpi hpo hpc
  have he := g6 limit hpi hpo hpe
  intro l hl
  haveI := (marks l hl).1
  have hg := (Measure.quasiMeasurePreserving_fst (ν := nest)).ae (discLaw_good hl)
  have hf := (Measure.quasiMeasurePreserving_fst (ν := nest)).ae ((marks l hl).2.1)
  have hgeo := (Measure.quasiMeasurePreserving_snd (μ := discLaw 2 l)).ae (g8 loops)
  filter_upwards [hi l hl, he l hl, hg, hf, hgeo] with x hix hex hgx hfx hΓ
  intro i hi0 p hp
  have h0 : S08.surroundsZero (occurrenceLoop i) := hi0.1
  have hs := hΓ.1 i
  have hsub := hΓ.2 i h0
  obtain ⟨q, a, b, ha, hlim, hb⟩ := disk_charts hs hsub h0 hp
  have hlen := hix i hs hsub h0 p b hb
  exact hole_of_boundary_measures hs hsub h0 hΓ.1 hgx hfx.2.2
    ha hb hlim ⟨hlen.2.1, hlen.2.2.1⟩ hlen.2.2.2
    (hex i hs hsub h0 p ‖q‖ a b ha hb)

end CriticalFK.P626

#print axioms CriticalFK.P626.E2_hole_plan
