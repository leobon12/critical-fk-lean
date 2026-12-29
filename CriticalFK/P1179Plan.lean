import CriticalFK.P1179Observations
import CriticalFK.P1179Marks
import CriticalFK.P1179Seen

/-! P1179: the five distinct spatial observations in P660.Gap8. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1179

/-- Sweeps, including cuts immediately before and after a designated jump.
Use P661's node/path convergence and PrimaryRequests to identify the finitely
many large children on a bounded time interval. P660.dense_cells pins the
remaining pieces; SweepMesh bounds the intervals between them. Prove both
inclusions; P1179.marks_avoid_nodes supplies the exceptional-mark estimate.
Files: P661Clauses, P661J1, P660Fill, I01DefsMosaicRequests. -/
def Gap1 : Prop := ObservationCase 1

/-- Terminal survivors, at start, an ordinary mark, or a designated jump cut.
At start use the caller's whole cell. Before its end, describe the survivor
by the children detached later, using P660.dense_cells and node convergence;
EndMesh controls the last interval. P1179.seen_cell_near gives one inclusion;
the reverse inclusion still needs a geometric covering argument.
Files: P661Clauses, P660Fill, I01DefsPrimaryExtraction. -/
def Gap2 : Prop := ObservationCase 2

/-- The active edge of a designated bridge. A fixed positive cutoff selects
a fixed limit jump, away from all cutoff equalities, for almost every fan.
Pin its tip between nearby children and use SweepMesh on the adjacent short
runs; the flag mesh makes the whole active edge converge to that tip.
Translate chronological names to primary addresses using the path matching
and PrimaryRequests. Files: P661J1, P661Clauses, P874Names. -/
def Gap3 : Prop := ObservationCase 3

/-- Whole face rings and their marked slices. Identify the designated face
using path convergence. Dense targets in the child's fresh target list pin
boundary slots: the survivor at the end of each target exploration is small
by EndMesh. RingBalance transfers inner to outer units; RingMesh controls
the intervals between these slots, in both directions and for both sides.
Files: P661Marks, P660Fill, S48DefsFan (EntryNear). -/
def Gap4 : Prop := ObservationCase 4

/-- Marked slices of the central ring. Use the blue root's dense target list
and the terminal survivors to pin its boundary slots in the common sphere.
EntryNear fixes their numerical positions; the central clause of RingMesh
fills the intervals between them. Include start/stop cuts and retain the
empty-set convention. No designated-jump selection is needed for this case.
Files: P661Marks, P660Fill, I01DefsRingPanels. -/
def Gap5 : Prop := ObservationCase 5

/-- P660.Gap8 from its five primitive geometric cases. Fresh cells are empty,
and all intersections below are finite. -/
theorem Gap8_plan (g1 : CriticalFK.P1179.Gap1) (g2 : CriticalFK.P1179.Gap2)
    (g3 : CriticalFK.P1179.Gap3) (g4 : CriticalFK.P1179.Gap4)
    (g5 : CriticalFK.P1179.Gap5) : CriticalFK.P660.Gap8 := by
  intro Ω Z _ _ _ _ T Φ hΦ h0
  filter_upwards [g1 Ω Z T Φ hΦ h0, g2 Ω Z T Φ hΦ h0,
    g3 Ω Z T Φ hΦ h0, g4 Ω Z T Φ hΦ h0, g5 Ω Z T Φ hΦ h0]
    with q h1 h2 h3 h4 h5
  intro P x e H L hs hm hr
  exact observationCauchy_of_cases _ (h1 P x e H L hs hm hr)
    (h2 P x e H L hs hm hr) (h3 P x e H L hs hm hr)
    (h4 P x e H L hs hm hr) (h5 P x e H L hs hm hr)

end CriticalFK.P1179
#print axioms CriticalFK.P1179.Gap8_plan
