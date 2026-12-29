import CriticalFK.P721Circle

/-! The two independent parts of the local contact comparison: obtaining
flat welded arcs on a full event, and comparing flat and circular charts. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint MoT
open scoped ENNReal Classical

namespace CriticalFK.P721
open S49 P626

/-- Construct a countable atlas of genuinely welded flat arcs, with inner-null
complement, simultaneously for every surrounding loop. Use the full tree
event from P438.U4_weldable_of (P438Main), Weldable2.inner/outer and the
contact_ray/contact_seam clauses (S41DefsWeld). Use
E2_success and the E1_marks area truncation to exhaust restarts. Use
P626.cells_inherit and P610.E2_free_of; inner chart nullness is transported
by P291.cg_chart. No inner/outer circular comparison is required. -/
def Gap1 : Prop :=
  S41.C1 → S41.C2 → E2_loops → E2_reach → E2_success → E1_marks →
    DiskAE HasAtlas

/-- Local deterministic covariance between two flat charts on the same
side of a simple loop. Cover their common edge by small intervals and use
the boundary extension of the chart transition, P291.cg_chart, restriction
of genuine critical limits (P62.Boundary.limit_restrict, P62BoundarySequence), and
P625.critical_map. Glue with Measure.restrict_iUnion_congr. The circular
conversion is already proved by flatComparison_of_overlap (P721Circle);
neither probability nor exploration is involved. -/
def Gap2 : Prop := FlatOverlap

theorem Gap3_plan (g1 : Gap1) (g2 : Gap2) : CriticalFK.P626.Gap3 := by
  intro c1 c2 loops reach success marks l hl
  filter_upwards [g1 c1 c2 loops reach success marks l hl] with x hx
  intro i hs hsub h0
  exact contacts_of_atlas (flatComparison_of_overlap g2) hs hsub h0 (hx i hs hsub h0)

end CriticalFK.P721

#print axioms CriticalFK.P721.Gap3_plan
