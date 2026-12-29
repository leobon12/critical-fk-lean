import CriticalFK.P594Main

/-! P594: plan. `UnitReaders` and Proposition 7.19 for maps with exactly n edges from eight
pieces. `NoOverlap c`, which some pieces assume, holds for every chart (`noOverlap` below), since
the pieces of an admissible mosaic are apart. -/
namespace CriticalFK.P594
open I01

/-- Holes, outside readings and the joint block readings are Borel on the raw sample, for each
scale P > 1. Idea: on every size k the space of maps is finite with the discrete sigma algebra and
the tape enters only through finitely many seeds, so every reading of the finite map is a countable
gluing of Borel functions of the seeds; the block payloads use the Borel reader r. Start from
`P191.measurable_sigma_out`, P538, P551Basic, P551Marks and the two open statements
`BlockReadoutBorel`, `ChartCutBorel` of P551 (same method). -/
def Gap1 : Prop := HoleBorel

/-- One hole of the map of random size: given everything outside of the disk at l, the number of
triangles inside has the law `S03.volumeLaw` of its perimeter, and volumes are nested. This is the
exact spatial Markov property of the decorated fan at one address, on the event `IsHole`: no block has a triangle
of the disk and no request starts in it. Idea: replace the filling of the disk at l (surgery of P481 to P486 and
I01DefsDiskSurgery); the weight 2^loops x^volume of `palmWeight` factors (S03.L3_2), the fan outside
does not change since children are sorted by perimeter only, and seeds outside have other birth keys.
Induct on the length of l; only sums over finite sets of maps occur. The hardest piece. -/
def Gap2 : Prop := FreshHole

/-- Perimeters of the disks divided by the scale converge, and the set of the holes is constant
from some size on, at almost every sample; it is read from tree, places and marks and also from
(T, axes). Idea: a disk is swallowed at a jump of an ancestor; it lies in a block
exactly when this jump is in the time interval of a retained sweep, or in the terminal of a block.
Jump times and cut times converge (PrimaryLabels, PrimaryCellComparison, ActualBlockLimits for the axes)
and differ almost surely, so the comparison is decided by the limits. The chronological addresses of the
requests (`mosaicCaller`: rank among the jumps above a cutoff) settle to addresses of the tree by PrimaryRequests,
since no jump has exactly the size of a cutoff. -/
def Gap3 : Prop := HoleLimits

/-- A chart of the map with n edges which leaves a sweep or a terminal to no block has a hole
below every finite set of addresses. Idea: the free sweep (or the first steps of the free terminal)
has a positive limiting duration, because a sweep has a step, does not cross a designated jump and its
ends are different marks or jumps; its route has infinitely many jumps in this interval, and the disks of
all but finitely many of them have an address below no element of E and contain none of the finitely
many callers of the requests. NoOverlap says that no block contains them. Start from the
limiting routes of S12.D7_1 and Gap3's comparison. -/
def Gap4 : Prop := HoleExists

/-- (a) The pair of random size at scale B(n+1) has n+1 edges with probability at least c/n.
(b) The limiting area of the sphere is the sum of the areas of the two central disks. Idea: (a) sum the
weights over perimeters k, l between B(n) and 2 B(n): two independent critical disks and the central ring;
the uniform local limit `S13.U7_4_reservoir` (P445) for the second disk and the scaling law of the first give
the bound; S03.L3_2 is the exact splitting. (b) 2(k+1) = volume + volume' + ring, and the ring has order B(n)
triangles, that is o(1) in the area unit; pass to the limit in PrimaryLabels. -/
def Gap5 : Prop := SizeLimits

/-- S_b and the actual continuations of block b are given by the same Borel maps for a pair
of random size and the maps with n edges on the same scales. Idea: the map is a composition of limits of
finite readings which depend on the scale only; the proofs of
`I01.ScaleParameterActual` and `I01.L7_15_projector_exists_actual` build it
from the scales and the chart code; carry two realizations through the same construction, or apply it to
their disjoint union with weights 1/2. -/
def Gap6 : Prop := PairBlockReaders

/-- One Borel map which rebuilds (T, axes) from the outside data and the continuations of the
blocks, for both sources on the same scales. Idea: the finite reconstruction (paste the child trees at their
addresses) is one map for each scale; its limit along the common scales is a Borel map on the set
where it exists, and both joint laws give this set full mass. -/
def Gap7 : Prop := PairReconstruct

/-- One Borel map which reads the outside data and the continuations from (T, axes), for both
sources on the same scales. Idea: the axes give the cut times, the tree gives the routes; the mode and
the tree of every entry are limits of finite readings of (T, axes) at the rational times next to the cuts, so the map depends on the chart code only. -/
def Gap8 : Prop := PairRead

theorem UnitReaders_plan (h1 : Gap6) (h2 : Gap7) (h3 : Gap8) : CriticalFK.I01.UnitReaders :=
  UnitReaders_of_pairs h1 h2 h3

/-- The pieces of a realized chart are apart, by admissibility. -/
theorem noOverlap (c : FiniteChartCode) : NoOverlap c :=
  fun _ _ _ h => h.1.2.2.2.2.2.2.2.2.1.2.2

/-- Proposition 7.19 for the maps with n edges from the pieces, the local limit theorem of the
reservoir and Theorem 7.17 for the actual charts. -/
theorem P7_19_actual_plan (h1 : Gap1) (h2 : Gap2) (h3 : Gap3) (h4 : Gap4) (h5 : Gap5)
    (h6 : CriticalFK.S13.U7_4_reservoir) (h7 : CriticalFK.I01.T7_17_actual) :
    CriticalFK.I01.P7_19_actual :=
  fun n Ω Ω' _ _ x y T T' F L N hx hy hs R hRx hRy c hc hr bound =>
    P7_19_repaired_core h1 h2 h3 h4 h5 h6 (T7_17_repaired_of h7) n Ω Ω' x y T T' F L N hx hy hs
      R hRx hRy c hc (noOverlap c) hr bound

end CriticalFK.P594
