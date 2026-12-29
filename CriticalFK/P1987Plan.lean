import CriticalFK.P1987Join
import CriticalFK.P1987Sound
import CriticalFK.P1987Keys

/-! P1987. **THE PLAN FOR THE TWINS** (`P1893.Gap7 = Build → Order → Settle → TwinDrafts`).
Words: x_i charts with the code c, K_i keys with the same typical limit s of the scales (`Duel`); `placeOf` the place in the twin of a cut of x;
`Drawn` the blueprint B is written with the data of the key in the order of x; `Marked` the marks stand at the places; `Echo` the map y shows them there.
Proved here: every key of positive mass is sound (`P1987Sound.keySound_of`); the pieces of a caller follow each other in a list, whose sums of
widths are the places (`P1987Row.row_of`, structure `Row`); THE TREE THEOREM `P1987Fit.tree`: if the numbers of blueprints B'_i behave like those of
legal B_i (`Tracks`), the B'_i can be finished to legal ones for large i; from it `P1987Join.legalFit_of`; the assembly `P1987Main.twins_of`. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal BigOperators
namespace CriticalFK.P1987

/-- QUIET KEYS. (1) All |discrepancies| ≤ P^(5/8) usually: copy `P1756.Gap6_of` with 5/8
in the place of 3/4: `P1756.cover`, `chunks_small` (Chebyshev, now P^(-1/4)), `nuisance_small`, `key_block`, `key_retained_zero`. (2) For v ≠ 0 and an integer q usually
∑ v_i disc_i ≠ q. If v_i ≠ 0 at a slice which is not retained: given the blocks and all other integers, `nuisanceMass` has the free Gaussian factor
exp(-e²/2P), so one value has a part O(1/√P) of the sum (`P1955Sums.line_sum`; `P1955Mean.mean_le`, `law_le`, `reference_small`: make the bad set depend on the blocks). If all these i are
retained: the raw sum of the runs of a slice with n ≥ δP outer edges has i.i.d. not constant terms (`rawDiscrepancy`, `S13.firstLaw`), so its largest point mass goes to 0; slices
are independent within a block and between blocks; short slices are rare (`P1431`). `P1987Usual.quiet_of` makes ONE family `ok` of all this. -/
def Gap1 : Prop := QuietKeys

/-- THE CHART DRAWS ITSELF. B: ring word, `childStep`, source, for a birth b the first `H22.poolLen c x b` entries
of its list as slot numbers, steps with the fillings (point disk at the entered steps), last disk; W from the boundaries: take `P1984Print.print`, `views` with the actual steps, runs and
disks (no trimming) and the proof in `P1984Legal`, `P1984Born`, `P1984Frames`. The one clause which fails for a single chart is `Legal.aim` at a caller which is kept whole
(its only old slot may be its source): along a `Duel` the number of its old slots contains the size of the bridge with coefficient ±1, so it goes to ∞: `P1986.Run`, `rim_cb`, `Comb.not_fixed`,
`P1988Bands.cuts_all`, `P1988Places.may_iff`; then `P1920.Aimed` gives the entry. Readers: `P1988Chart.reader_index`, `reader_alive`. `Drawn` with the own key: `placeOf` at a cut is the cut (`P1987Row.row_of`:
`Row.first`, `Row.stop`); words, runs, disks and rows are those of `rawChartKey` (`P1752.rawOf`, `durOf_eq`, `P1921Rings`, `P1921Desig.cut_place`, `P1921Back`); `even` is `SidesBalanced`. -/
def Gap2 : Prop := OwnBlueprint

/-- THE MARKS CAN BE PUT. u' on the mark n of a request: clock marks at (place + 1/2)/τ(P'), ring marks at (cut + 1/2)/(length of the ring), a
ring mark which is 1 in x stays 1; solve time = lo + (hi - lo)·u'. One mark has one place: `P1752.spot_same` (same caller or ring), or no sweep lies before it. Inside of the window: place/τ and
cut/length converge to sums of durations and to a quotient of sums of outer numbers (`Duel.near`, `Row.first`), and these are no rational numbers (`Generic.times`; `Generic.sizes` with w = numerator -
q·denominator); in x they lie in the closed window (`P1752.spot_floor`). Jumps add a bounded number. `dur`, `outer` positive: `Generic.long`, and outer numbers have a limit > 0. `unit`: a cut which is not
the end of the ring stays away from it. Tools: `P1752Box` (`Mark`, `use_spec`), `P1752Main.off_edge`, `P1752Near`. -/
def Gap3 : Prop := MarksFit

/-- THE NAMES SELECT THE SAME JUMPS. For every B drawn with K_i: the jumps of one kind beyond ε P' (or κ times the central ring) before a designated jump are as many as in x.
Count piece by piece along the list of `P1987Row.row_of`: in a sweep both words are near one path without a leap at the cutoff (`Generic.leaps`): `P1957Count.num_near`, `P1957.Gap3_of`, `P1984Leaps.clear_near`,
`calm_near`; the true size of a ring step differs from its raw size by at most P^(3/4) (`Drawn.even`, `SidesBalanced`): `P1984Swap.counts_near`; designated jumps: their sizes over P converge to one limit which is no
cutoff (`Generic.sizes`). Order of the pieces: `Duel.kind`. x itself: `Selects`, `Ranked` of x are read as in `P1984Jumps.print_selects`, `P1960Read`; cutoffs are > 0 (`MosaicPiece.Valid`, `name_step`).
`centralWindow`: runs.sum - runs.length is a sum of discrepancies ≤ P^(5/8) (`Quiet.small`), and the ring grows like P (`P1984Leaps.central_int`, `central_generic`). -/
def Gap4 : Prop := NamesFit

/-- THE WORDS OF THE KEYS ALONG THE CHARTS. β a = poolBirth (X 0) a; A b = the slices whose rings are cut into disks with the birth b (for [0] the slices of the central
ring; `P1986.ins`), T b = `P1987Keys.Group c (A b) K_x K` (`group_duo`, `val_mem`, `inner_mem`, `dip_mem`: sizes, outer and inner numbers, sources, entries, side minima). E = callers with a retained terminal. B'_i: along the
list L a of `Fixes` (`Row`) put for a sweep its word in K_i (retained: with its fillings; free: a ring step with runs of the sum and number that the raw step needs, any child), for a bridge its size, for a ring the slices of K_i (free
slice: any runs with the numbers of the key), point disks at births; list entries ι a from the key, all others 0; source 0 for heirs and non-readers; rests of E from the key. `Tracks.strip`: the strips are the pieces of L a. `Tracks.rest`: the
row of K_i is an affine form (`Sound.rows`, `disk`; `RowCompiles` of c), equal to the perimeter at x_i: `P1987Keys.form_transfer` with `Quiet.free`; all rows of the block are then ≥ 0. Last clause: `Row.first`, `Row.stop`
with k' = K_i, `P1987Sound.keySound_of`, `Quiet.small` for `even`. No legality has to be shown: that is the tree theorem. -/
def Gap5 : Prop := Sheets

/-- THE TWIN SHOWS THE PLACES. `Plays` gives the steps of y at each caller up to the stop: write a structure like `P1984Play.Game` (`kept`, `step`,
`born`, `caller` there). `jump`: the big steps of y before the stop are those of B, so the rank (same marks, `Marked.rank`) selects `placeOf l` by `Ranked` (`P1984Place.desig`, `P1921Desig.desig_piece`, `piece_desig`). `cut`: marks by
`Marked.clock`, cuts at jumps by `jump`, start is 0 (`P1984Place.time`, `stp_eq`, `cut_stop`). `stop`: the terminal of a (`P1921Shape.stop_terminal`; for y only `stopStep` = largest end of a piece: `placeOf` is monotone, `P1987Row.place_sweep`,
`place_jump`). `slice`, `middle`: the ring of y has the length `RingDrawn.length`, then `Marked.slice`, `middle` (`P1984Place.outer`). `blue`: `Plays` and `Drawn.middle`. -/
def Gap6 : Prop := ReadOrder

/-- THE TWIN IS PARALLEL TO x. By `Echo` all cuts of y are `placeOf` of those of x, and `placeOf` is strictly increasing on cuts and jumps, since every step of x lies in
a sweep (positive duration, `Marked.dur`) or at a jump: `P1987Row.row_of`, `place_sweep`, `place_jump`. So `SameKind.order`, `child` (with `Plays`: `childStep y b = B.born b`, `Drawn.born`), `side` (`Drawn.bridge`, `ring` keep the sides). `birth`: `Plays`, `Scene.birth`.
`index`: y takes the first entry of the list which is allowed: `Plays` (list and target), `Aims` (`P1984Birth.fresh_birth`, `caller_next`, `P1988Lists`). `caller`: `Legal.own`. `ring`, `slices`: `cutOf` counts the slices before, all of positive length (`Marked.outer`).
`shape`, `window`, `unit`: `Marked`. `SidesBalanced`: `Drawn.even`. Size and red length of the ring: `Legal.ring`, `Scene.window`, `P1984Play.red`. Compare `P1984Good`. -/
def Gap7 : Prop := ReadParallel

/-- THE KEY OF THE TWIN. y is a good chart and shows the pieces at the places, so each piece of `rawChartKey c y P' m'` is read off B: sweeps (`Drawn.word`, `kept`, `Sound.ends`, `word`, `deco`, `sweep`), slices
(`Drawn.ring`, `middle` with `RingDrawn.sums`, `kept`; `Sound.outer`, `runs`, `chunk`), sources and entries (`Drawn.source`, `entry`, `birthMarkValue`), bridges, retained terminals (`Drawn.rest`, `Sound.disk`; if a terminal row of the block were negative, the disks of
the block would be empty, against `Legal.rest`), rows (`Sound.rows`: rows are perimeters, inner numbers and first coordinates of the pieces). Follow `P1984Key`, `P1984Hide`, `P1984Read`, `P1921Back.key_eq`, `P1752.rawOf`. `IsProper`: a cut which is not the end of its ring in x has
slices behind it, so also in y. `P1752.Twin`: J = slices or sweeps before the mark, g = jumps before it, by `Echo` and the definitions of `placeOf`, `cutOf` (`P1752Clock.clock_place`, `P1752Ring`). -/
def Gap8 : Prop := ReadKey

/-- **THE PLAN.** -/
theorem Gap7_plan (h1 : CriticalFK.P1987.Gap1) (h2 : CriticalFK.P1987.Gap2) (h3 : CriticalFK.P1987.Gap3) (h4 : CriticalFK.P1987.Gap4)
    (h5 : CriticalFK.P1987.Gap5) (h6 : CriticalFK.P1987.Gap6) (h7 : CriticalFK.P1987.Gap7) (h8 : CriticalFK.P1987.Gap8) : CriticalFK.P1893.Gap7 :=
  twins_of h1 keySound_of h2 h3 h4 (legalFit_of h5) h6 h7 h8

#print axioms Gap7_plan
#print axioms keySound_of
#print axioms tree
#print axioms row_of
#print axioms form_transfer
#print axioms group_duo
end CriticalFK.P1987
