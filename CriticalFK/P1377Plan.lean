import CriticalFK.P1377Data

/-! P1377: fixed target edges, coverage on one primary face, and chronological
selection are independent obligations. Their assembly preserves the target. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical
namespace CriticalFK.P1377

/-- A fixed entry of the target list of a fresh primary caller has Cauchy
physical edge traces. Follow the entry through the negative children retaining
its old rim until it is the first eligible target (only finitely many earlier
targets). EntryNear, P661.marks_good and PathNearLate must also exclude
terminal remainders along this route. EndMesh shrinks its late survivor;
a later fixed child, Seen, and
P660.dense_cells pin its location. Finite target preservation is in I01DefsFan
and the route-incidence files. -/
def Gap1 : Prop := SeenProperty TargetsCauchy

/-- Cover a fixed primary face slice by finitely many target edges of its
fresh child, in both directions. Use P661.marks_dense, EntryNear, and exact
facePanel incidence to bracket the slice by target entries; RingMesh fills
the intervening intervals. The parent path and PieceGeometry must identify
OUTER positions: total RingBalance alone is not a prefix-sum estimate.
No convergence of target edge positions is requested here. Files: P661Marks,
I01DefsRingPanels, S48DefsFan, P660Fill. -/
def Gap2 : Prop := SeenProperty FacesCovered

/-- Resolve each fixed chronological face selector to a fixed primary parent
and child. Use P1153.matched_ev / P661J1, almost-sure avoidance of rational
cutoffs in both scale units, and P874.jump_name / mosaicCaller_letter along
the address. RingBalance identifies the positive limiting outer length.
Unfold readMosaicPiece and use P1179.pieces_get for the final slice equality;
eventual validity removes absent selectors and empty intervals. -/
def Gap3 : Prop := SeenProperty FacesResolved

/-- The exact requested proposition, reduced to three independent geometric
and naming statements. The finite-net and mark assemblies are proved. -/
theorem Gap4_plan (h1 : CriticalFK.P1377.Gap1)
    (h2 : CriticalFK.P1377.Gap2) (h3 : CriticalFK.P1377.Gap3) :
    CriticalFK.P1179.Gap4 := by
  intro Ω Z _ _ _ _ T Φ hΦ h0
  filter_upwards [h1 Ω Z T Φ hΦ h0, h2 Ω Z T Φ hΦ h0,
    h3 Ω Z T Φ hΦ h0] with q ht hc hr
  intro P x e H L hs hm hp
  exact caseCauchy_of_targets _ (ht P x e H L hs hm hp)
    (hc P x e H L hs hm hp) (hr P x e H L hs hm hp)

end CriticalFK.P1377
#print axioms CriticalFK.P1377.Gap4_plan
