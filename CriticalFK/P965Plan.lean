import CriticalFK.P965Assembly
import CriticalFK.P1513

/-! P965: plan for `P551.Gap4`. Admissibility settles by `P548.Gap1` (proved: `P1513.Gap1_of`) and `P548.Gap2`; there is no gap number 1. For an eventually admissible chart
the boundary type is a function of finitely many small readings (`signature_congr`, `boundary_fixed`); these settle
because all marked places have sharp differences and every interface is an arc of a rim or of a side list. -/
noncomputable section
namespace CriticalFK.P965
open I01

/-- If all pieces are valid from some size on, admissibility is eventually constant. Tools: `P865Nest`,
`P865Owner`, `P1483.finite_inj`, positive limit areas (`P1159.TreeGood`). -/
def Gap2 : Prop := P548.Gap2

/-- One caller: least side lengths between clock cuts differ by a constant or by a number tending to infinity. Idea:
`P1374.follow` and `P1374.end_of` give the limit node and the limit times of the cuts; J1 convergence (`P1374.Base`)
gives the limits of the least lengths, infima of a coordinate of the limit path with left limits. For almost every
path and marks two such infima are equal only if they are attained at the same single time, inside both windows or at
the same designated jump; then the finite least lengths are equal. A side which a step does not touch has the same length
before and after it. No-coincidence: independent increments, S08.P5_11 with P5_11a, U5_11_ladder; carry it to the nodes of
both kinds of extraction by `P1159.raw_has`, `P1159.exact_has` (look at `P1159Nice`), marks by Fubini as in
`P1159Quiet`. -/
def Gap3 : Prop := LevelsSharp

/-- All marked places of one caller (`Mark` in P965Defs), given the levels. Idea: divide by the scale; sources and
targets have uniform limits (`PrimaryLabels`, `P1311Birth.birth_limit`), ring cuts have the limits mark times size
(`SliceBalance`, `P1311Times.ring_limit`, `chunk_limit`; `MarksSeparate`: a mark cuts one axis), a bridge moves places
by a shift and a reflection. Induct over `Mark`: each pair is related by an exact integer identity or has different limits.
Test cases: the two ends of a ring, `rimLen` and 0, the length before and after a jump, the reductions modulo `rimLen`.
Laws are carried as in Gap3. -/
def Gap4 : Prop := LevelsSharp → PlacesSharp

/-- Finite: the interfaces of ring slices are arcs of the rims of the two roots, of the inside and of the survivor. Idea:
letters of one colour have ranks 0,1,2,.. in the word, `baseIndex` is monotone along the ring, so a slice is an
interval of ranks; `S03.ringBase`, `faceBase` give the slot of a rank. Use `P490.ct`, `P490.run_true`, `P872.count_word`,
`P865.central_panel` (how to open `centralPanel`), `P1312.step_leave` (how to open `facePanel`), `P656.boundary_get`,
`P656.sideNumber_injective`. The index formulas were tested by brute force on all small rings. The last clause of
`FacePlaces` follows from `PeelState.Valid`. -/
def Gap5 : Prop := CentralPlaces ∧ FacePlaces

/-- Transports out of sweeps, given the sharp places. Idea: a sweep creates the heights from `low` to the length of
a side (`P965.survive`) and the active slot; a consumer of the same caller reads heights again, below a designated bridge
the rim is the top of the side list (`P799.bridgeBoundaries_of`, `first_left`, `first_right`), below a ring nothing is
common. So common labels form at most a few arcs with ends at marked places; on an arc the difference (or the sum)
of the two indices is constant and is a difference of marked places up to a constant, so its sign and order settle by
`PlacesSharp`; long arcs decide `transportReversed`. -/
def Gap6 : Prop := PlacesSharp → CentralPlaces ∧ FacePlaces → TransportsFixed MosaicRequest.isSweep

/-- Transports out of slices of the central ring and of designated rings, given the sharp places. Idea: by `CentralPlaces`
and `FacePlaces` the created labels are arcs of the rims of the roots, of the inside, or new slots of the caller after
the jump at the heights of `Mark.slice`; the rest is as in Gap6. New cases: the arc through slot 0 of a rim, a red or
inner rim is read backwards, a fresh terminal at `.start` reads its rim from its own root (value 0 for the first slice). Only
these two kinds of pieces besides sweeps create interfaces (`quiet_port`). -/
def Gap7 : Prop := PlacesSharp → CentralPlaces ∧ FacePlaces → TransportsFixed MosaicRequest.isChunk

/-- The place of the first and last label of each interface among the named labels of each interface. Idea: every end is a
marked place or one slot beside it (`survive`, `first_left`, `first_right`, `CentralPlaces`, `FacePlaces`); it lies in
another interface, or before another end, according to the signs of differences of marked places, which settle by
`PlacesSharp`. The active slot, the paired slot and the target are treated by hand (`I01.MosaicPiece.inputs`). Nothing on
transports is asked. -/
def Gap8 : Prop := PlacesSharp → CentralPlaces ∧ FacePlaces → EndsFixed

theorem Gap4_plan (hT : CriticalFK.S48.TreeExists) (hF : CriticalFK.S48.FanTheorem) (h2 : Gap2) (h3 : Gap3) (h4 : Gap4) (h5 : Gap5) 
    (h6 : Gap6) (h7 : Gap7) (h8 : Gap8) :
    CriticalFK.P551.Gap4 :=
  have hp := h4 h3
  gap4_of_parts (P1513.Gap1_of hT hF) h2 (h6 hp h5) (h7 hp h5) (h8 hp h5)

#print axioms Gap4_plan
#print axioms signature_congr
#print axioms admissible_settles
end CriticalFK.P965
