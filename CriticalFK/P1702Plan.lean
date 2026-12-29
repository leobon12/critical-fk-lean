import CriticalFK.P1702Loops
import CriticalFK.P1702Pin

/-! P1702, plan for `P1637.Gap5` (`P1637.SpatialFromPlaced`). Proved: almost every sample is `Ready` (`P1702Ready`), and at a ready sample
mesh, area, filling, degree, unit (`P1702Size`, `P1702Area`, `P1702Sides`) and, from the five pieces below, loops, central loop and
orientation (`P1702Loops`, `Ready.bare`). The pieces are deterministic: no measure on samples, one point `y`. Shared lemmas which are proved:
`window_label` (`P1702Label`: labels of a birth are points of the later cells which keep them), `Ready.pinned` (`P1702Pin`: the central ring at the
fraction θ of the blue perimeter is near the label θ of the blue disk), `address_unique` (`P1702Limit`), `Ready.small` (`P1702Area`). -/
noncomputable section
open MeasureTheory Filter
namespace CriticalFK.P1702

/-- The placed central loops converge to the central loop. Idea: `Ready.pinned` gives near every fraction θ of the blue perimeter a place where the
central ring is near `W θ`, the image under `e y false` of the label θ of the rooted blue disk; `W` is continuous, injective on [0,1) and runs through the
trace (`Fits`, `P1702.Ready.sides_real`). Take N such pins with gaps below δ. Between two pins the slice of the ring has few BLUE bases, so it is small: the clause of
`h.mesh` for slices of `centralPanel` (use it as in `P1378.Gap5_of`, `P1179.one_mesh_iff`, and the proof of `P1378.slice_net`). Hence the
placed loop, run through in its cyclic order with a piecewise linear time change, is uniformly near `W`. The time change between the parametrization of `P1656.loopH`
and the base numbers `centralPanel.slice lo hi`: `P1655`, `P1656`, `P1378Ring`. End with a bound of `ST3.dLoop` by one common time change (either direction is allowed).
The last slice ends at the root: use pins near 0 and near 1. Files: P1702Pin, P1378, P1378Ring, P1656. -/
def Gap1 : Prop := CentralNear

/-- The placement is positive from some size on. Idea: `S09.PositivePlacement` can be read at ONE closed curve with its inside. By `Ready.pinned` at three
fractions θ₁ < θ₂ < θ₃ and the mesh clause for the central slices, the finite central ring passes near three distinct points `W θ₁`, `W θ₂`, `W θ₃` in this cyclic order, and the
blue side, which holds the cell of the caller at `[]`, is near the image of the ball under `e y false`. By `Ready.upright` the map `e y false` keeps the orientation, so the
limit order around the blue side is the direct one; in the finite sphere the order of the blue bases around the blue disk is direct in the reference chart
(`P481.BoundaryOrientation_of`). If the placement were negative (dichotomy: `S09.PositivePlacement` or its composition with the reflection, see `P495ChartOrientation`,
`P495.PositivePlacement.post`), the order would be the reversed one, a contradiction for three distinct points. Orientation calculus of discs and homeomorphisms:
`P1700Weld` (`direct_trans`, `direct_symm`). Do not assume Gap1; only pins are needed. Files: P481Orientation, P495ChartOrientation, P1700Weld, P1702Pin, P1637Defs (`Upright`). -/
def Gap2 : Prop := PlacedPositive

/-- The placed loop around a disk below the root converges to the rim of its limit cell. Idea: let `a = b ++ [i]`. The ring of the step which cuts the cell off
crosses the triangles outside of the slots of the disk at `a`; that the loop through `outerFlag` is this ring is in the proof of `P1480.face_side` (P1480Side).
The rim of the cell is the closed curve of the labels of the disk at `a`. For a dense set of its places: a later cell below `a` which keeps the entry of the list of the birth
`a` pins the ring there; the point is the label by `window_label` (used from `b := a`, `Φ.Fresh z a`), as in `P1702.label_pinned`. A positive address is always fresh
(`Rim.child` starts a new rim at a positive jump). Slices of the ring with few OUTER bases are small: `RingMesh` in `h.mesh`; from slots of the child to
outer bases, for every slice: `SliceBalance` in `h.mesh`. Then uniform nearness along one time change as for the central loop. The target `l` is ANY simple
loop with this trace: two parametrized simple loops with one trace have `dLoop` 0 up to direction, see `P1702.address_unique` and the treatment of
occurrences in P1702Loops, P39. Tracks: `P1480.face_track`, `P1480.entry_track`, `P1480.covered` (P1480.lean). -/
def Gap3 : Prop := ChildNear

/-- Both perimeters of the loop around the disk at a positive address. Idea: the loop through the outer flag of the disk at `a` is the ring of the face step which cuts
it off (`P1172.event_face`, P1172Caller; `P1480.face_side`, P1480Side). Its perimeter on the side of the child is the number of slots of the filling, `filling.1`,
and this divided by the scale tends to `(q y).2.1 * Φ.size z a`: `Ready.len` (P1702Size). The perimeter on the other side is the number of outer bases, `runs.length` against `runs.sum`
of the step; the ratio tends to 1 by `RingBalance` in `h.mesh` (its error is a multiple of the scale), which also needs that the event is large: `size z a > 0`
from `Φ.positive z a`. Which side is blue depends on the colour of the disk; the statement is symmetric, so do both colours by one lemma. Words of the events: `PrimaryRequests`
(`h.requests`). Test: `S03.bluePerimeter` and `S03.redPerimeter` count links of the interface, not vertices; compare with `P1161.window_perimeters` for the central loop. -/
def Gap4 : Prop := ChildLength

/-- Every loop which is not small is found at one of finitely many addresses. Idea: fix ε. By `P1378.Fine.mesh` only finitely many limit cells have diameter at least
ε/8; take a finite tree `K` of addresses, closed under prefixes, such that all cells left outside are small, with the areas and the lengths left (`Ready.small`, P1702Area;
`P1374.big_near`, P1374Base). `F` is the set of the positive addresses in `K` other than the roots. A finite loop `c` which is not central and not around a disk of `F`
lies on one side of the central loop; follow it down the tree: at each caller either it stays in one child, or it is hit by a step of the sweep, or it is
the ring of a step. Child in `K`: go on (finitely many times). Child outside of `K`: then its cell is small. Ring of a step: the child is selected with a small jump (`P1374.jump_kid`,
`P1374.jump_selected`), and the ring is small by the ring clause of `h.mesh`. Hit by the sweep between two large steps: `SweepMesh`, and `EndMesh` after the last one, bound the whole window.
The bookkeeping of the pool of loops of a caller is done in `P1484.window_hit`, `P1484.survivor_hit`, `P1484.pool_of`, `P1484.state_cover` (P1484, P1484Run); P1484 proves the like statement for
hidden loops. -/
def Gap5 : Prop := LoopsCaptured

/-- **The goal**, from the five pieces and the named step `S48.FanMesh` (which the caller `P1637.bare_of` has too). -/
theorem Gap5_plan (hM : CriticalFK.S48.FanMesh) (h1 : CriticalFK.P1702.Gap1) (h2 : CriticalFK.P1702.Gap2) (h3 : CriticalFK.P1702.Gap3)
    (h4 : CriticalFK.P1702.Gap4) (h5 : CriticalFK.P1702.Gap5) : CriticalFK.P1637.Gap5 := by
  intro Ω Z _ _ _ _ T Φ hΦ h0 Y _ _ x q e hx hq hl h
  filter_upwards [ready_ae hM Ω Z T Φ hΦ h0 Y x q e hx hq hl h] with y hy
  exact hy.bare h1 h2 h3 h4 h5

end CriticalFK.P1702
#print axioms CriticalFK.P1702.Gap5_plan
