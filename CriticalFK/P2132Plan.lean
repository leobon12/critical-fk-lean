import CriticalFK.P2132Join
import CriticalFK.P2132Size
import CriticalFK.P2132Free

/-! P2132: PLAN of `P2051.Gap6` (two different lines to one piece rarely give places which are near on one loop).

Idea. A rim is cut into windows of ρ P / 2 slots. If a place p has on the same rim a partner at distance ≥ ρ P which is near on the loop, then the loop fills the rim between the two (contiguous), and the short way
on the loop goes around the outside; so in its window p stands within β P of the end of the stretch of its loop (`RimOrder`, `P2132Count.up_card`, `down_card`). There are at most K / ρ windows. Two lines of one direction have a
partner at the fixed distance |w - w'| ≥ ρ P (`SepLines`), two lines of opposite directions are nearer than ρ P at few slots only. On two different rims only the ends of slices of one ring are near on one loop (`RimsApart`).

Proved: the count for two lines (`P2132Count.two_card`), the passage from almost every sample to most charts of one size (`P2132Prob.up_to`, `sep_likely`), the bound for the number of slots (`P2132Size.short_likely`), the
elimination in the unit of the scale (`P2132Free.gen0`, `rim_free`, the hard step of `Gap5`), the choice of the constants and the assembly (`P2132Join`). Open: the five pieces below. `Gap1` to `Gap4` are finite statements on
one scene, without a limit; `Gap5` is a statement on almost every sample, without estimates of probabilities. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2132
open I01 P1856 P2051

/-- ONE RING. The triangles of a `RingPanel` (`facePanel`, `centralPanel`) are ONE loop, numbered in the order of the loop. Lemma: a way of L steps between the triangles number a and b of a ring with N triangles has |a - b| ≤ L or N - |a - b| ≤ L (one step of
`ST1.interfaceGraph` stays in a triangle or goes to a cyclic neighbour: `ActiveModel` with `faceNext`, for the central ring `RingInOriginal`; `P1343Ring`, `P1619Shape.panel_shape`, `central_shape`, `P1972Cut.panel_read`). A slice is an interval of triangle numbers
(`baseIndex` is monotone); its rim (`RingPanel.interface`, a `zipIdx` of a filtered list) lists the outer, or the inner, bases in the order of these numbers, so differences of positions are at most differences of numbers. `RimOrder`: `between` is trivial (one loop), `low`, `high`: the way
around the outside passes all bases below p and above p'. `SliceEnds`: two slices with one common loop are slices of one ring, disjoint by `MosaicPiece.Separate` (`Plain`: different numbers in the block are different requests); a way out of an interval passes one of its ends. -/
def Gap1 : Prop := Base → ∀ S : Scene, S.Fit → Plain S → (∀ q : ℕ × ℕ, IsRing S q.1 → RimOrder S q) ∧ SliceEnds S

/-- ONE SWEEP. Its rim y is (active slot, side list from the top), without the labels which were there at the start (`freshSides`); position = distance from the active slot. Follow the raw word (`PeelState`, `SlotFrame.replace`, `P965Moves.survive`, `P1647Slots.side_later`,
`side_old`, `top_old`, `P1804Kept`): a face step puts the outer bases of its ring, without the root, on ONE side, in cyclic order, and the last one on the active slot; a bridge takes off a top part of one side. So the slots of one ring on a side are contiguous, in the order of the ring (number of the base
minus position is constant, up to the sign), and no ring has slots on both sides, except that the active slot stands in both lists at position 0 (`SweepSides`). Rings of different steps are different loops (their panels are disjoint and each panel is a whole loop). Then `low` and `high` follow from the
lemma on the ring in `Gap1` (a way of L steps between the bases number a and b: |a - b| ≤ L or N - |a - b| ≤ L; prove it here again in a private form, or take it over when it is compiled). -/
def Gap2 : Prop := Base → ∀ S : Scene, S.Fit → Plain S → (∀ q : ℕ × ℕ, IsSweep S q.1 → RimOrder S q) ∧ SweepSides S

/-- WHOSE LOOP. The triangle of a label on a rim belongs to a ring: to the ring of a step inside the sweep, or to the ring of the slice. A ring is a whole loop, and a sweep contains whole rings (`MosaicPiece.cell`, `exposedOperation`, `RingPanel.sides`). So if places of two different pieces are on one loop and one of
the pieces is a sweep, then this sweep contains a triangle of the other piece, against `PiecesDisjoint` (a clause of `finiteMosaicAdmissible`; `P1619Block.Scene.owned`, `P1619Pieces`), and against `Separate` for two operations of one caller. Two rings may be slices of one ring; nothing else is claimed. -/
def Gap3 : Prop := Base → ∀ S : Scene, S.Fit → Plain S → Owners S

/-- THE TWO SIDES OF A RING. A line means that a label of the rim (i,z) is consumed by the piece k (`P2051Rows.mem_values`, `Line`), so it is on the boundary of a state of the caller of k. A label on the outer side (z = 0) of a designated ring of the caller n, step l, lies on the boundary behind this step: it can be met again only at n after step l, or below a
bridge child of n which is born later. A label on the inner side (z = 1) lies on the boundary of the child which is born in this step inside the ring, and is met only at this child and below it. No address has both properties. The boundaries of different callers have no common labels, except along a line of children. For the central ring: z = 0 is the root [], z = 1 the root [0].
The proofs of `P1338Seen.source_seenF`, `P1345Seen` (`inner_seenC`, `own_seenC`, `root_seenC`), `P1684Seen` contain this for large sizes; here it is one realized chart: `P1338.face_child_new`, `P1647Slots` (`old_later`, `oldBoundary_sub`), `P872.step_data`, `P1343.ring_data`. The loops t, t' only say that both slices belong to one ring. -/
def Gap4 : Prop := Base → ∀ S : Scene, S.Fit → Plain S → OneSide S

/-- TWO ROWS OF ONE PAIR OF PORTS, at one good sample (`P2132.good_ae`: `P1338.Good`; no probability). Follow the numbers e of the labels of the port q from the piece which makes them to the piece which uses them, as `P1345Cov` to `P1345Consume` do (`RimC`, `AnchC`: e = a + σ b with finitely many constants a), but with ONE family L of constants for both sides and with a
clause on differences instead of the values at the formal point: every difference of two members of L_n is g N_n + Y, with N_n = `rimLen` of the caller n and Y a reading from above n (`P1338.Above`), and it is 0 from some size on or at least ρ P. In the coordinate `pos` (height k on the left: -(1+k), on the right: 1+k) L_n does not change during the peeling of n; the target is the origin.
Birth of a child at a bridge: the rim of the child is a stretch of ONE side of n, so all constants are shifted by the same reading. Start of the child: the constants are a + i N with i in {-1,0,1}, N the rim of the child. For i ≠ i' the new difference (i - i') N + g N_n + Y is not small in the unit of the scale: this is `P2132.rim_free` (proved; N = H - K - 2 for two lengths of
one side of n). At the place where the labels are made there is one constant, and N/P has a positive limit. A child inside a ring sees no older label. The active slot stands on both sides, with a difference D_t = size of the disk at the cut t: `P2132.size_free` (proved): D_t is free unless both sides have their lengths of the start, and then D_t is the rim. Terminals: the port 1, read
from the root, continues the port 0 (n + m = D), and gives the same constants; the port 1 has the active slot also at n = D, again a shift by D_t. Direction: `P1684.many_natural`, `P1684.spread_of`: more common labels than any number (then the direction is the natural one), or all of them at consumer position 0 (then one value for each port and direction). A reading which tends to a limit
different from 0 in the unit of the scale is ≥ ρ P from some size on: `P1338.Good.sharp`, limits from `P1645`, `P1680.Site.lows`, `P1681`. -/
def Gap5 : Prop := Base → ∀ C : Case, PlainCase C → ∀ bound : ℕ, ∀ᵐ s ∂C.law, s ∈ stableChartEvent C.x.primary C.c bound →
  ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ j in atTop, SepLines (C.scene j s) ρ

/-- **`P2051.Gap6` from the five pieces.** -/
theorem Gap6_plan (h1 : CriticalFK.P2132.Gap1) (h2 : CriticalFK.P2132.Gap2) (h3 : CriticalFK.P2132.Gap3) (h4 : CriticalFK.P2132.Gap4)
    (h5 : CriticalFK.P2132.Gap5) : CriticalFK.P2051.Gap6 := by
  intro hB C hC Z _ ε hε bound θ hθ
  exact likely_of C hC Z bound hε hθ (fun S hF hP => order_all (h1 hB S hF hP).1 (h2 hB S hF hP).1)
    (fun S hF hP => rims_apart (h1 hB S hF hP).2 (h2 hB S hF hP).2 (h3 hB S hF hP) (h4 hB S hF hP))
    (fun θ hθ => sep_likely C hC bound (h5 hB C hC bound) hθ) fun θ hθ => short_likely hB C bound hθ

end CriticalFK.P2132
#print axioms CriticalFK.P2132.Gap6_plan
