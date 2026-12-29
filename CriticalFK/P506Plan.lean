import CriticalFK.P506Assembly

/-! Eight independent finite tasks for chronological geometric realization.
The joined-sphere target is already proved by JoinedDiskRealization_of.
All interfaces below are closed propositions defined in P506PlanDefs. -/
noncomputable section
namespace CriticalFK.P506

/-- Transfer the exact cap incidences to the interior disk.
Use P481.exists_joined only for orientation context; the input is any exact J.
P490Cap.ring_ind/ring_occ fix boundary colour, P490Flag.origin_turn fixes turns,
and P160 boundary lemmas identify the base darts. Handle p=0 by no_exact_joined_point.
Sources: P490Cap.lean, P490Flag.lean, P160*.lean, P506Selectors.lean. -/
def Gap1 : Prop := InitialGeometry

/-- Lift a represented bridge assembly to two embedded children.
Unpack Represents and its DiskIsomorphism, restrict T.dart to each summand,
and transport the active reroot using P503.isReroot_exists/isom_transport.
Choose point anchors from the old bridge's actual endpoint flags, using
DiskGeometry.colour; these are essential when a child is a point.
Sources: P503Isom.lean, P490Bridge.lean, I01DefsPeeling.lean. -/
def Gap2 : Prop := BridgeSplitting

/-- Lift a represented ring assembly to embedded children.
Restrict the face-model dart equivalence, then reroot the survivor at ringRoot.
The inner point anchor is a ring flag; the outer point anchor is the old tip.
Use P503.faceIsom_iff, P490Ring.RW and P490Face face-link identities to
check these corner equalities, including zero runs and zero child perimeters.
Sources: P503Assemblies.lean, P490Ring.lean, P490Face.lean, P490Flag.lean. -/
def Gap3 : Prop := RingSplitting

/-- Every certified split inherits incidences and physical containment.
Use P490.bridge_sub_left/right and face_sub_inner/outer for nonboundary next;
bridge_turn_left/right and ring turn identities supply the vertex equalities.
Transport through EmbeddedReroot; derive boundary colours from the same models.
Cell containment includes the entire edge skeleton and the repaired point anchors.
Sources: P490Disk.lean, P490Bridge.lean, P490Face.lean, P490Ring.lean. -/
def Gap4 : Prop := SplitInheritance

/-- Draw the bridge move with finitely many original flag half-edges.
Read the selected split using embeddedSplit_certificate and its reroot witness.
The right-bridge terminal tip can require the next active edge; use the installed
advanceRegion_eq_repaired, never just the old edge. Enumerate rational corner lines
with flagNumber/numberedFlag; P490Flag gives the seam endpoint equalities.
Sources: P506Selectors.lean, P506Repair.lean, P490Bridge.lean, P490Flag.lean. -/
def Gap5 : Prop := BridgeDrawing

/-- Draw the ring move along the exposed finite string of flags.
Use the selected EmbeddedFaceModel and its direction-dependent survivor reroot.
P490Ring link_inv/root_inv/outer_inv identify adjoining vertices; P490Face identifies
which ring flags were removed from the children. Finish along the next active edge.
Encode corner-to-corner segments rationally, including the empty inner/outer disks.
Sources: P490Ring.lean, P490Face.lean, P490Flag.lean, P506Repair.lean. -/
def Gap6 : Prop := RingDrawing

/-- Glue finite valid flag paths, with both endpoint clamps.
First prove continuity of each flagLinePoint from convexity of triangleSet and
P266 uniformization existence/uniqueness; do not invoke the unfinished ST1 theorem.
Glue on finitely many closed unit intervals using Valid's seam equalities, then
repeat for the list of codes. Empty codes are constant; the hypothesis supplies
their endpoints. Sources: P266Geometry.lean, P266Flags.lean, I01DefsPolygonal.lean. -/
def Gap7 : Prop := FinitePolygonalGluing

/-- Finite recursion and containment bookkeeping.
The three local surgery contracts are premises, so this proof can proceed
independently of Gap2--Gap4. Use embeddedSplit_spec/certificate, F14.retained_wf,
and induction on fuel to match runSegment and extract indexed successors.
Each advanceRegion lies in its parent cell by SplitInheritance and
sideOrigin_mem_trace/tip_mem_cell. Sources: P506Selectors.lean, P506Repair.lean,
F14DiskProofs.lean; no drawing or topology theorem is used. -/
def Gap8 : Prop := FiniteTrace

theorem SegmentGeometryRealization_plan (h : CriticalFK.I01.D10_2)
    (h1 : Gap1) (h2 : Gap2) (h3 : Gap3) (h4 : Gap4)
    (h5 : Gap5) (h6 : Gap6) (h7 : Gap7) (h8 : Gap8) :
    CriticalFK.I01.SegmentGeometryRealization :=
  SegmentGeometryRealization_assembly h h1 h2 h3 h4 h5 h6 h7 h8

#print axioms JoinedDiskRealization_of
#print axioms SegmentGeometryRealization_plan
end CriticalFK.P506
