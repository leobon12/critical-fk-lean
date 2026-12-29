import CriticalFK.P876Repair

/-! The exact text proposed for `I01.MosaicPiece.inputs`, and its equality with the function
`P876.pieceInputs` which the corrected statement uses. -/
noncomputable section
open scoped Classical
namespace CriticalFK.P876
open I01

def installedInputs {x : PalmSample} (p : MosaicPiece x) : List (List (ℕ × ℕ)) :=
  match p.request with
  | .sweep _ _ _ => match p.before, p.after with
    | some z, some w => z.freshSides w.disk.boundary
    | _, _ => []
  | .bridge _ _ => match p.before, p.events.head? with
    | some z, some e => (z.freshSides (e.after.disk.boundary ++ e.child.boundary)).map
        fun l => l.map fun a => (a.1, 0)
    | _, _ => []
  | .face _ _ | .chunk _ _ _ _ => match p.before, p.events.head? with
    | some z, some e => if p.holdsRoot then
        z.freshSides (e.after.disk.boundary ++ e.child.boundary) else []
    | _, _ => []
  | .terminal _ _ => match p.after with
    | some w => if p.last = 0 ∧
          ((mosaicCaller x p.request.address).map (·.fresh)).getD false = true
        then [w.disk.boundary.zipIdx] else
        [(w.frame.active :: w.frame.left.reverse ++ [w.frame.target]).zipIdx,
          sideLabels w.frame .right]
    | none => []
  | .fresh _ | .central _ _ => []

theorem installedInputs_eq {x : PalmSample} (p : MosaicPiece x) :
    installedInputs p = pieceInputs p := by
  rcases p with ⟨r, f, l, b, a, ev, s, t⟩
  cases r
  case bridge =>
    cases b <;> cases h : ev.head? <;>
      simp [installedInputs, pieceInputs, MosaicPiece.inputs, MosaicPiece.holdsRoot, h]
  all_goals rfl

#print axioms installedInputs_eq

end CriticalFK.P876
