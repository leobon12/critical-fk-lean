import CriticalFK.P1893Main
import CriticalFK.P1893Mass

/-! P1893. **THE PLAN FOR THE SURGERY ON MAPS**. The assembly `P1893Main.surgery_of` is proved.
C mass = Gaps 1, 2 (the mass itself follows from P1920); D1 = Gap 3; D2 = Gaps 8 to 10; E is proved.
Words: a caller is a disk of the exploration, a reader is a caller on which a request works (`P1302.readsTarget`), a loose caller is kept whole
and inherits the list of an earlier birth (`P1893.Loose`). Definitions: `P1893Model`, `P1893Tree`, `P1893Parts`. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal BigOperators
namespace CriticalFK.P1893

/-- EVERY LEGAL PRESCRIBED CHART IS THE CHART OF A MAP.
First half, one side of the ring: build the disk of a caller from the last step to the first with `P480.fatt_exists` (any child filling and any
rest are allowed), the children first (the addresses are a finite tree); then the tape: source in the cell of `source`, entries of the list in
their cells, one coin for each ring step (`P480.Full.of_explores`, `P1595Walk`: `Pict`, `Walk`; `P1595Tree`: `IsTree`, `Good`, `good_of`, `caller_chain`; the keys of
different callers are different, `Good.keys`), all other seeds dense (`P1920.aimed_of`). The labels of `Views` say which entry a caller takes first:
compare `FanCaller.target` along the frames. Second half: ring word with the runs `B.runs` (`P480Runs.ring_of_runs`), sphere and tapes from
`P1596Law.joint_law` (an event of positive mass is not empty), `P1596Tape.tapes_match`, and carry the callers over with
`P659.CallerRel.trace`, `P1596Steps.code_related`, `step_related`, `P1596Address.caller_step`. -/
def Gap1 : Prop := Build

/-- ONE MAP, MANY TAPES. (b) `Relist`: keep the finite map of x, change
the entries of the lists only (each new entry is a cell of positive length, so there is a tape u; `P1302.seeds_box`, `P1595.cell`; the keys of the births are different,
`P1595.Good.keys`). A reader keeps its entry, hence its target and its trace (`P1404Agree`, `P1404Soft.all_soft`); a loose caller finds T; no caller, source or coin
changes. All pieces are the same objects, so `Draft`, key, layout, `npart` are the same; the interfaces change at loose callers only, there they are
`wholeInputs` (unfold `MosaicPiece.inputs`; `P1598Env2`). A birth which is no reader has the list []. `P1920.Gap1` is the case in which no entry changes. -/
def Gap2 : Prop := Mass ∧ Relist

theorem gap2_of (h1 : P1920.Gap1) (h2 : P1920.Gap2) (h3 : P1920.Gap3) (h : Relist) : Gap2 := ⟨mass_of h1 h2 h3, h⟩

/-- ADMISSIBLE BY ORDER. Every clause of `finiteMosaicAdmissible` and of `H22.Balanced` for y follows from the same
clause for x, since it reads equality and order of cuts only: `Valid`, `Separate`, `NoGap`, `Closed`, `Tight` by `order`, `child`, `desig`, `ring`, `slices`; marks by
`shape`, `window`; `c.key.Valid` by `birth`, `index`. Disjoint pieces: callers form a tree, and a step in no piece of x is in no piece of y (`P865.Adm`, `P872.At`,
`P1597Foot`, `P1597Main` read backwards). Covering: every step before a terminal lies in a sweep or at a designated jump whose child is a caller
(`P1921Shape.covered`), every ring is covered since its slices are linked; then triangle by triangle as in `P1883Cover.cover_of`, `P865Central.central_full`, `ring_full`.
Different addresses give different disks: two children of one caller leave at jumps of different requests. -/
def Gap3 : Prop := Order

/-- EXCHANGE OF THE NUISANCE DATA AT ONE KEY. Read a blueprint off x (`sheet a`: source, `pool`,
`codeOf`; views from the boundaries), put in the decorations, runs and free terminal disks of n: the raw moves, the outer and inner numbers of every
slice (they are in the key) and the perimeters stay, so it is legal and no place moves. Ranks stay: near a typical scale no step lies within
P^(3/4) of a cutoff (`Generic.leaps`, as in `P1923.Gap3`), and `Even` moves the size of a ring step by at most this. Gap1 gives y; it is parallel to x
at the same marks, Gap3 makes it a good chart. Same code: x and y have the same views, so all interfaces correspond by one injective map of
labels with the same indices (inner cuts: `P965.innerBefore` at the ends of the slices is a sum of discrepancies in the key); `portSignature` and `transportValues`
read only equality of labels and indices (`P965Signature.signature_congr`). Tools: `P1598Class`, `P1921Forth`, `P1921Back`, `P1597Swap`. -/
def Gap4 : Prop := Build → Order → Exchange

/-- ALMOST ALL SCALES ARE TYPICAL. The relations are countably many. Without minima (e = 0): linear forms of the first
coordinates have no atoms, `P1923.Gap1` (P1955; the constant q changes nothing), `P1754Null`, `P1754Full.off_full`. Times: `P1752.SpreadDurations` (`P1752.Gap2`);
`long` follows. Leaps: `P1923.Gap2` (P1956), the same for the cutoffs in the unit P. New: the minima. Given first coordinates and durations the raw
word of a sweep has independent steps with prescribed ends (`P1297`, `P1426.Gap1_of`, `P1427.Gap2_of`). Show that a relation in which `runMin i a` occurs has mass ≤ C ε + o(1)
in a window ε: fix all steps but those in a time interval around the place of the minimum, and use the spread of the sum of these steps; compare
`P1645.RawGeneric` and its proof (`P1645Plan.Gap3`), which treats the free path: the bridge has a bounded density to it away from the end. -/
def Gap5 : Prop := Typical

/-- READINGS SETTLE NEAR A TYPICAL SCALE. For charts of one kind each side minimum is, for large i, ONE integer combination of raw integers: first
coordinates, minima of the raw words of the sweeps, inner numbers of slices, plus a constant. (Order of the pieces as in `P1923.Gap5`; a minimum over
several sweeps and jumps is attained in one piece, since the limits of the candidates differ by `Generic.sizes`.) Divided by P the raw integers tend to the values at
s: the minima since the paths converge and do not jump at their ends (`Generic.leaps`), inner numbers by `KeyTypical`. So a reading is either a trivial combination, then constant, or
its limit is not 0 by `Generic.sizes`: `tame`, `large`, `source`. The induction over `Seen` is the one of `P1645Plan.Gap7`, `Gap8` (`P1645Places`, `P1645Tame`, `P1645Final`). `tops`: the active slot after a
sweep is new, since the minimum is not at the end; at a bridge it is decided by two minima (`P1647Tops`). Birth forms: `P1923Defs.birthForm`, `ledgerForm`. -/
def Gap6 : Prop := Settle

/-- TWINS. x is a chart with the code c and the key k near s, k' another key near s. Blueprint of
k': the words of the sweeps of k' in the order in which the pieces of x follow each other, designated jumps with the sizes of k' and the sides of x, rings cut into
the slices of k' (runs of nuisance slices: any with the sums of the key), terminal disks of k', sources and entries of k'.Y; an entry which nobody takes is the
slot 0 of its rim; a loose caller gets any allowed target. Legal: by Gap6, applied to charts x_i with keys → s, all side minima and all places
of x are of the order P; those of the blueprint are the same combinations of the numbers of k', so they have the same limits (argue with sequences as
`P1893Main.twin_charts`). Retained terminals: compiled perimeter and perimeter of the walk are affine forms which agree at k, so near s they are the same form,
else s lies in a null set or `ok` fails. Marks: u' puts every mark at its sum (`P1752.clock_place`, `ring_place`, `spot_floor`), inside of its window by `Generic.times`, `sizes`. Then Gap1,
`Parallel` to x, Gap3; the key by `P1752.rawOf` and the proof of `P1921Back.key_eq`. -/
def Gap7 : Prop := Build → Order → Settle → TwinDrafts

/-- THE LOOSE TARGETS CAN BE CHOSEN ALIKE. n loose, t_i its target in x_i. Along a subsequence either t_i - r is constant for a reading r at n: put T_i = r + this
constant in y_i. Or |t_i - r| → ∞ for all readings r: take a subsequence with t_i/Q → θ; if a reading r has the limit θ put T_i = r ± √Q with the sign of t_i - r,
else T_i = ⌊θ Q⌋. By `Firm.tame` (differences are readings) T_i lies for large i on the same side of every reading as t_i, at the same finite distances. T_i is an old slot: a slot at the height h of the
side is old iff h is below the least length since the start (`P965.low`, a reading), and then its place at the parent is its place plus a reading; go up
to the birth (`P1649Slots`, `P1649Child`, `P965.Mark.born_left`, `born_right`). Lists: keep the entries of the readers, put slot 0 at all other numbers and append the
T of the loose callers (their rims are disjoint). Then `Relist`. Finitely many loose callers one after the other. -/
def Gap8 : Prop := Relist → Matched

/-- PORTS SETTLE. `P1649` proves this for the finite samples of an extraction at fixed marks. Its files without `p.finite` (`P1649Ctx`, `Loc`, `Own`, `Slots`,
`Arc`, `Arcs`, `Num`, `Read`, `Port`, `All`, `Tame`) use the marks only through `stp`: let the marks change with j. Then prove its structure `Ctx` from `Firm` (instead of `P1649Holds`): `sharp` from `tame`, `large`,
`source`, `tops` are fields, births and siblings from `alike` (`SameKind.child`), order from `alike`. New are the interfaces of the callers which are kept whole: a
birth shows its whole rim from the root; a loose caller shows two arcs which end at its target: `LooseSharp` says that this end is sharp. End with
`P965.signature_fixed`. -/
def Gap9 : Prop := PortsSettle

/-- TRANSPORTS SETTLE. The same change in `P1647` (sweeps: `P1647Arcs`, `Chain`, `Slots`, `Settle`, `Final`) and `P1648` (slices: `P1648Places`, `Outer`, `New`, `Reach`,
`Main`), which prove `P965.TransportsFixed`: the slots of a created interface which a consumer still has are finitely many arcs with marked ends; on each arc the
two indices differ by a constant, whose sign and order settle, and an arc is empty, of fixed length, or long; so the orientation settles too. The target of a loose
caller is an end of an arc, never an origin of indices (both interfaces count from the active slot). Ports without interface: `P965.quiet_read`. -/
def Gap10 : Prop := TransportsSettle

/-- **THE PLAN.** The conclusion is the repaired surgery; `P1893.twins_of`, `exchange_of`, `lists_of` give what the users of `H22.Surgery` need. -/
theorem Surgery_plan (h1 : CriticalFK.P1893.Gap1) (h2 : CriticalFK.P1893.Gap2) (h3 : CriticalFK.P1893.Gap3) (h4 : CriticalFK.P1893.Gap4)
    (h5 : CriticalFK.P1893.Gap5) (h6 : CriticalFK.P1893.Gap6) (h7 : CriticalFK.P1893.Gap7) (h8 : CriticalFK.P1893.Gap8)
    (h9 : CriticalFK.P1893.Gap9) (h10 : CriticalFK.P1893.Gap10) : CriticalFK.P1893.Surgery :=
  surgery_of h2.1 h2.2 (h4 h1 h3) h5 h6 (h7 h1 h3 h6) (h8 h2.2) h9 h10

/-- What the two users get: twins, and the exchange of the nuisance data. -/
theorem users (h : Surgery) : CriticalFK.H22.TwinsExist ∧ CriticalFK.H22.Gap3 := ⟨twins_of h, exchange_of h⟩

#print axioms Surgery_plan
end CriticalFK.P1893
