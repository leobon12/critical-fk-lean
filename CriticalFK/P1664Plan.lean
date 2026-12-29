import CriticalFK.P967Plan
import CriticalFK.P1664Main
import CriticalFK.P1664Replay

/-! P1664: what is missing for `P967.Gap4`. Proved here: the list of names of the disks of an actual
block (`decode`), the freshness of the numbers for one name (`spot_bound`), the integration over the
marks (`disks_of`), and the replay of a name in a matching fan (`seed_replay`). Missing are three facts
on the LAW of the filling of a named disk and one deterministic fact on the numbers which are read. -/
namespace CriticalFK.P1664

/-- THE SURVIVOR AT A STOPPING RULE IS CRITICAL (only the root caller of one disk, no descent).
Idea: `f w = some l` holds exactly when the prefix `w.take l` is one of the words `v` with `f v = some v.length`
(`Stops`), and these words are prefix free. So cut the event by `v` and put `q n` = sum over the `v` with last
perimeter `n` of the probability of the prefix `v`. For one `v` do the induction of `P959.trace_mass` (P959Mass.lean)
with "the first steps are `v` and the survivor, rooted at its active slot, is `C`" in place of "word and detached
fillings": every step is `P480.step_atom` (P480Mass.lean; crit of the disk times coin = step mass times crit of
child times crit of survivor), summed over the child with total mass 1. The survivor of the physical run is
`P1172.survivor_run`/`survivor` (P1172Caller.lean); a new root by `P651.boltzmann_reroot`, `P651.reroot_spec`.
Start: the numbers of source and target are independent of filling and coins and give the split, as in
`P800.Gap3_of`, `P798.Gap1_of`, `P952.word_atom_le` (P952.lean). No step and a window: the disk itself with a new
root. No step and a fresh caller is excluded in `spotAt`; perimeter 1 has no target, so nothing happens.
Only an upper bound for each filling is needed. -/
def Gap1 : Prop := RootSurvivor

/-- FROM THE ROOT TO EVERY SPOT OF THE FAN OF ONE DISK.
Induction along the list of rules, for all perimeters and valid windows at once. Empty list: `whole` is
`P480.crit k`; `kid f` is `P657.FillingFactorization` (`P800.Gap3_of`: detached fillings are independent and critical given
the record; `f` reads only the word); `front f` is the hypothesis. A rule `f` in front: take the coupling `Q` of
`P842.Gap5_of` (arguments `P841.Gap4_of`, `P804.Gap7_of`, the windows of `P799.Gap2_of`, `P798.Gap1_of`, `P800.Gap3_of`; see
`P657.FanBranch_plan` for the call). The number `i = f word` is a function of the record, the child has positive
perimeter (else no disk with `0 < C.1` is found below it), and `seed_replay` (P1664Replay.lean) moves the disk from the
detached caller of the first map to the start caller of the input number `i`, whose law given the record is
`fanLaw` of its perimeter: use the induction for this input and average the `q` over the record. Valid windows of
the children by `P657.WindowGeometry`. Outer measures and the average as in `P910.branch_step`, `P910.subHit_le`
(P910Branch.lean); `found_measurable` (P1664Borel.lean) for the events. Perimeter 1: no step. -/
def Gap2 : Prop := RootSurvivor → FanSpots

/-- FROM ONE DISK TO THE FREELY MIXED PAIR.
`P659.readTapes_joint_law` (P659.lean): under `pairLaw P` the code (perimeter and the two disks) and the two localized
tapes are independent, with laws `mixedCode P` and `seedsLaw`; under `mixedCode P` each of the two disks is critical given the
common perimeter `p`, and `palmBlue x = p`. So for fixed `p` the disk of one side with its tape is an input of law `fanLaw p` and
`FanSpots` with the window `none`, the rules `fs p` and the spot `s p` gives numbers `q p`; average them over `p`.
Transfer of the spot from the pair to the capped disk: `P659.readTapes_coupling_ae`, `P659.readTapes_match` and the caller relation
in its proof (P659Transport.lean, P659Targets.lean), then `P843.fresh_replay` (P843Replay.lean) and `found_replay` (P1664Replay.lean; the first
disk is the root disk itself; its tapes are dense almost surely, `P657.DenseSeeds`). Red side: the colours are
exchanged, which is the `twist` of `Replay`. -/
def Gap3 : Prop := FanSpots → PairSpots

/-- THE NUMBERS INSIDE OF THE FOUND DISK ARE NOT READ (deterministic, one map, two tapes).
`Fit D`: `P1118.child_fit`, `state_fit`, `rerootAt_fit`, `mosaicCaller_fit` (P1118Pieces.lean) with induction along `walk`. For the second
tape follow the run with an invariant "every caller on the way has the same record in both tapes, and the darts of `D`
are darts of the next disk". A key in the range of `P1118.diskIndex D J` names only slots of `D` or a loop inside of `D`
(P1118Keys.lean). Numbers read before `D` is found: source and pool of a caller above `D`; its key has a boundary slot which
the run removed (`P843.caller_trace_lost`, `Lost.key_ne`, P843Birth.lean, for the slot itself and not only for the key); and
the coins of the loops beside the roots of the executed steps, which have no dart in the later disks (`P956.event_congr`,
`P956.route_congr`, `P956.event_sep`, `P956.trace_sep`, P956Geometry.lean; `P872.at_disj`, `child_at`, `exact_event`). `kid f` may read the word after the birth
of `D`: that part of the run stays in the survivor, which is disjoint from `D`. `front f` with `Stops f`: the
first `l` steps agree in both tapes, the later ones may differ and `f` does not see them. A whole disk below a
rule is the child itself; its own source is not read by `spotAt`. -/
def Gap4 : Prop := SpotBlind

theorem Gap4_plan (h1 : CriticalFK.P1664.Gap1) (h2 : CriticalFK.P1664.Gap2)
    (h3 : CriticalFK.P1664.Gap3) (h4 : CriticalFK.P1664.Gap4) : CriticalFK.P967.Gap4 :=
  disks_of (h3 (h2 h1)) h4

end CriticalFK.P1664

#print axioms CriticalFK.P1664.Gap4_plan
#print axioms CriticalFK.P1664.seed_replay
