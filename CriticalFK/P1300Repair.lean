import CriticalFK.I01StatementsActualDensity

/-! P1300, the two repairs, as compiled texts under this name. Nothing here changes a shared
definition: `inputs` is meant for `I01.MosaicPiece.inputs` (I01DefsSlotChart), `ownedDarts` for
`I01.MosaicPiece.ownedDarts` (I01DefsMosaics). This file must compile before AND after the change of
`I01`; everything about the old texts is in `P1300Evidence.lean`. -/
noncomputable section
open Set MeasureTheory
open scoped Classical
namespace CriticalFK.P1300
open I01

/-- The disk of this terminal starts afresh: the test of `MosaicPiece.terminalCell`. -/
def FreshStart {x : PalmSample} (p : MosaicPiece x) : Prop :=
  p.last = 0 ∧ ((mosaicCaller x p.request.address).map (·.fresh)).getD false = true

/-- REPAIR 1, only the case `.terminal` differs: the boundary of a fresh retained disk is read
from its own root, which the exact surgery fixes; neither source nor target is read. -/
def inputs {x : PalmSample} (p : MosaicPiece x) : List (List (ℕ × ℕ)) :=
  match p.request with
  | .terminal _ _ => match p.after with
    | some w => if FreshStart p then [w.disk.boundary.zipIdx] else
        [(w.frame.active :: w.frame.left.reverse ++ [w.frame.target]).zipIdx,
          sideLabels w.frame .right]
    | none => []
  | _ => p.inputs

/-- After the repair the interface of a fresh terminal is a function of its disk. -/
theorem inputs_fresh {x : PalmSample} (p : MosaicPiece x) {a : S12.Address} {t : MosaicTime}
    (hr : p.request = .terminal a t) (h : FreshStart p) {w : PeelState _} (hw : p.after = some w) :
    inputs p = [w.disk.boundary.zipIdx] := by
  unfold inputs
  simp only [hr, hw, if_pos h]

/-- REPAIR 2, only the case `.bridge` differs: a designated bridge owns the darts of its two
glued edges, that is the darts of the disk before which go to neither of the two new disks. -/
def ownedDarts {x : PalmSample} (p : MosaicPiece x) :
    Set (S03.TutteSide (ST1.representative x.2.1.1.1)) :=
  match p.request with
  | .bridge _ _ => {d | (∃ z, p.before = some z ∧ d ∈ range z.disk.dart) ∧
      ∀ e ∈ p.events, d ∉ range e.child.dart ∧ d ∉ range e.after.disk.dart}
  | _ => p.ownedDarts

end CriticalFK.P1300
