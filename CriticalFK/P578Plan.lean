import CriticalFK.P578Gain

/-! L10.15 for the actual ordinary experiment, from seven independent pieces: one exact
law, three estimates for the raw walk and the rings, three readings of a given word.
Everything between them (averages over sizes, sources and targets, rerooting, products
of windows, the reference mass, the constants) is proved in the files `P578*.lean`. -/
noncomputable section
namespace CriticalFK.P578

/-- LAW OF A PREFIX. A critical disk of perimeter `p` with fair coins, explored towards the
slot `x`, begins with a given finite marked word (complete fillings included) with at least
the mass prod(marked mass) * f(end)/f(p), if the word never reaches or cuts off the target.
Route: induction on the word. One step: the pair (child, next) determines the disk `T`
(`BridgeAssembly`, `FaceAssembly`, `IsReroot`), the choice in `targetedSteps` finds it again
(uniqueness of the splitting: P487Unique, P503Bridge, P503FaceTransport, P503Reroot:
`reroot_source_unique`, `P578.reroot_target_unique`), masses by `P503.bridgeAssembly_stats`,
`faceAssembly_stats`, `P504.signed_disk_atom`, `P160StepMass`; one coin for a ring, and
`diskLoops` shows that enough coins are left; `slotDestination` moves `x` by the increment of
its side, so `Survives` is what is needed; the fuel (darts + 1) suffices since every step
removes darts. Files: I01DefsActual10Ordinary, P503*, P504*, P487*. -/
def Gap1 : Prop := PrefixLaw

/-- LATTICE MASS OF A GAP. A raw word of `lam*r+O(1)` steps ends at a prescribed point of the
box `ζP` and stays in the larger box `κP` with mass at least `c/P²`. This is stronger than
S20.U10_5_localMass, whose box radius `η` is not under control. Route: with `η` from
`P393.stay_mass_ge` cut the word in three parts: in the first two at most one large step on
each coordinate brings the walk within `ηP` of the end point (jump mass from the third clause of
`S08.L5_10e` or from `S03.U3_criticalDisk`, other steps small by `stay_mass_ge` summed
over the box, at most one jump in the band so nothing is counted twice), in the last part
`stay_mass_ge` gives the exact end. Pass from marked words to raw moves by the push-forward
of `markedContentLaw` (P397Laws, P161). `P393.clock_upper` for the clock. -/
def Gap2 : Prop := OffsetMass

/-- SMALL MOVES AND ONE LOSS. (a) Words of at most `Λr` steps stay in the box `δP` with
probability bounded below: sum `P393.stay_mass_ge` over the end points of a box, and for
shorter words forget the end of a longer word (all marked words of a length have mass one).
(b) A bridge which loses between `aP` and `bP` slots has probability at least `c/r`: sum
`cStar⁻² f(j)` over the band with the lower bound of `S03.U3_criticalDisk`
(`P75.U3_criticalDisk_of P73.E3_3_of`), and `P = (2/π²) r log r`. -/
def Gap3 : Prop := SmallMass ∧ LossMass

/-- ONE LARGE RING WITH PRESCRIBED CHUNKS. For each length `k` in the band sum the weight
`2^-(k+l) f(l)` over the run vectors which contain both chunks at the place `m k`. The other
runs are free independent geometric variables of mean 1 and variance 2; Chebyshev gives
that the total lies in `[k/2, 2k]` and that the two sums next to the label deviate by at
most `v/1000 P` (the last run of the first chunk is small because of `ChunkFits`), with
probability at least 1/2 for large `P`; `f(l)` is comparable with `log P/P²`, and
there are about `P` lengths, so the total has order `log P/P`, that is `1/r`. The weight does
not change when the runs are reversed. Tools: `P578.run_probability`, `P578.run_list`,
`S03.U3_criticalDisk`; compare P1298Vanish (variance of geometric runs). -/
def Gap4 : Prop := RingMass

/-- READING, QUIET CASES. If the trace begins with `mainWord R A Gm Gp Z` and preparation and
tail are small, the record of the sample is `R` and all strict buffers hold; no aperture, or the
label `H` lies on the initial wall. Finite computation: `T.path` is `wsum` of prefixes, at the
cut `t-outer` the label is `protectedCut` below, so `Inside` holds from time 0 on; the central
oscillation is at most `v/20+v/1000 < v/5-inset`; the width of the list is the perimeter
(at least `100 jump P`) up to `10 jump P`; `W ≥ t+outer+⌈r⌉`; `offspring` is not used
because `hasHelper` is false. Files: I01DefsActual10Records, I01DefsActual10Traces. -/
def Gap5 : Prop := QuietReading

/-- READING, A LARGE RING BEFORE THE WINDOWS. As in the quiet case, but the last state
outside is the one before the ring: `aperture = ⟨positive, A₀.length⟩`. In the ring
the label is at the corner `ringIndex` (left: `1+cut-a₁`, right: `k-2+a₁-cut` in the reversed
runs), so `SegmentTrace.seam` gives the two chunks and `innerSlot` the slot `sum - S(m)`; the
slots of `H ± near` are `d₀` after and `d₁` before it, hence `anchorDistance` is `d₀-(s-y)`
and `d₁+(s-y)`, and `InnerFits` gives the recorded offsets. `initialPolygons` has margin
`J.1`; the run is longer than its outer cut and stays wide. -/
def Gap6 : Prop := GainReading

/-- READING, A LARGE LOSS AFTER THE WINDOWS. The first state outside is the one after the
bridge: `aperture = ⟨negative, t+outer+Z₀.length⟩`; the slot of the label is `lossSlot`, the
slots of `H ∓ near` are exactly `near` after and before it (`up = -near`). The rest is
as for the ring, without seam. -/
def Gap7 : Prop := LossReading

theorem L10_15_actual_plan (h1 : CriticalFK.P578.Gap1) (h2 : CriticalFK.P578.Gap2)
    (h3 : CriticalFK.P578.Gap3) (h4 : CriticalFK.P578.Gap4) (h5 : CriticalFK.P578.Gap5)
    (h6 : CriticalFK.P578.Gap6) (h7 : CriticalFK.P578.Gap7) :
    CriticalFK.I01.L10_15_actual := by
  intro d e he
  have hk : e.kind ≠ .survivor := he.2.2.1
  rcases hkind : e.kind with _ | _ | _ | _ | _
  · exact quiet_case h1 h2 h3.1 h5 he (Or.inl hkind)
  · exact gain_case h1 h2 h3.1 h4 h6 he hkind
  · exact loss_case h1 h2 h3.1 h3.2 h7 he hkind
  · exact quiet_case h1 h2 h3.1 h5 he (Or.inr hkind)
  · exact (hk hkind).elim

end CriticalFK.P578
