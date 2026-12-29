import CriticalFK.P1645Places
import CriticalFK.P1645Equal

/-! P1645: plan for `P965.Gap4`. Every marked place is an integer combination of basic readings (`mark_seen`), so it is enough that all
readings are tame (`places_of`). For this one follows a line of bridge children upwards. All statements are typed in `P1645Defs`. -/
noncomputable section
namespace CriticalFK.P1645

/-- Limits of the side minima. For a caller with limit node `v` all cuts are good and each side minimum, divided by the scale, tends to `limLow`, the infimum of
the side of the limit path between the limit cuts. Idea: `P1644.set3_ae`, `P1644.cut_all` turn a cut into `Cut p ω a v f t`; `window_or` (P1645Equal) gives 0 or
a window `Win`, and `P1644.mn_limit` the existence of the limit m. Then m = `lowLim`: `P1644.above` gives m ≤ the values inside, `lim_before`, `lim_after`,
`lim_flat` (P1644Steps) with `mn_le` the ends, `P1644.seen` applied to `mn_arg` that m is a value or left limit in the window; a window in the wrong order gives
`sInf ∅ = 0`. New: the limit time of a designated jump is `rankTime`, by `P1374.at_of`, `sep_exists`, `P1153.rk` (look into `P1374.jump_selected`; the rank is unique).
Good fixed times: `Cut.lt` and the positivity clause of `P1644.Fine`. Deterministic at one sample. -/
def Gap1 : Prop := LowsConverge

/-- Measurability up to null sets of `lowLim` between two cuts, of `GoodSpec`, of the time of a cut. Idea: `G` is jointly measurable (`P1311.G_measurable`), the
rank of a jump is a statement "there are r times σ1 < .. < σr < τ and no further one", so the graph of `rankTime` is a projection of measurable sets:
`MoT.Pf.S18_N7m.nullMeasurableSet_proj` (used in the same way in `P1160.good_null`, `P1644.fine_null`). `lowLim < x` says that a rational time of the
window, or one of its ends, or the left limit at the first end has a value below x (right continuity). `IsRank` contains 0 < κ, so the time of rank r is
unique (finitely many jumps above κ up to a time: `P1153.finite_big`). Joint evaluation: `P145.measurable_path_joint`, `P145.measurable_leftLim_joint`. No
probability. -/
def Gap2 : Prop := LowMeasurable

/-- No accidental relation on the raw path of two independent Cauchy processes. Idea: a value is taken at one place of the path only (`P1644.no_revisit`,
`fixed_value`, `raw_two`), so the different values with coefficient not 0 have different places; take the LAST place. If a rational time q separates it from
the others, then given the path up to q the last value is a constant plus a function of the shifted path, which has no atoms: infimum over a window which starts at q
(`P1644.split_ae`, `value_ne`, `avoid_level`: a fixed level is never hit exactly). If several values stand at the same last time, it is a fixed time (the sides are
independent with a density) or a designated jump (value before and after, and the value of the other side): the jump size has no atoms given the rest, by the
Poisson process of jumps or by `P156`, `P1311.corner_misses` (look how these avoid a level). Two independent sides: `P143.raw_pair`. Wrong windows have the value 0 and are
excluded by `x ≠ 0`. First cut this piece into these two cases. Measurability by `MoT.Pf.S18_N7m.nullMeasurableSet_proj` as in P1644Raw. -/
def Gap3 : Prop := RawGeneric

/-- From the raw path to one path of `uniformSplitLaw`. Idea: `uniformSplitLaw 1` is the mixture of `cornerLaw (u, 1-u)` over u in (0,1) (P1311.split_misses shows how to open
it). For fixed u: all good cuts lie before a rational time H below the lifetime; `P149.corner_prefix_avoids` (with `P149.L5_1_of`) carries the null set of
`RawGeneric`, written for the path stopped at H, to the corner path; stopping at H changes neither the ranks nor the infima before H. The model is
`P1644.corner_two`. So all classes cancel except the two starting values: E₁·l·u + E₂·l·(1-u) = c with integers E₁, E₂. If E₁ ≠ E₂ this fixes u, a countable set of u; so
E₁ = E₂ = d and c = d·l. The bad set is measurable by `LowMeasurable` with constant cuts and `limPath_measurable` (P1645Equal). -/
def Gap4 : Prop := RawGeneric → LowMeasurable → PathGeneric

/-- One fan: the source number and then the path at an address are absolutely continuous to free ones, GIVEN paths and source numbers at the strict ancestors. Idea: this is
`P660.ask_law` and `P660.node_law` with a parameter: `P660.ray_law` is the kernel identity for the node at depth d given the past (nodes at smaller depth and ALL
marks). The conditional path has the law of a free path with the split which `ask` gives; the split is read off a mark which no ancestor has read (`P660.unread_null`, with
null sets which depend on the past), the source number of the address itself is read by no ancestor either. Induct over the depth as in `node_law`; disintegrate
`unitLaw` over the split (`h.2.1` of `IsFan`: the path law is the split mixture). -/
def Gap5 : Prop := FanChain

/-- The same in the limits of both kinds of extraction, in the unit of the scale. Idea: raw extraction: the law of the limit tree is the law of a pair of fans, scaled by the
length of the root (`P1644.free_exists`, `P1644.raw_has`, `P1159.raw_has`; `P661.treeLim`: the path at `a` is `limPath (Φ.path ..) (length · size)`); given the length the two
sides are independent fans. Null sets pass to the exact sizes by the bound `P964.Ext.bound` for one side of the loop (`P964Law`, `Conv.obs`, `P964.keyed_ae` is the
model; this is why `above` reads only the addresses on ONE side). The size of a node is a function of the jumps of the paths above it, or keep it as part of the
past. Measurable versions: `P661.node_aemeasurable`, `P964.Ext.tree`, `Conv.source`; `limPath_measurable` (P1645Equal). -/
def Gap6 : Prop := FanChain → ChainLaw

/-- All readings without ring cuts are tame. Idea: write a reading at `n` as a finite list of side minima and sources at `n` and at its ancestors up to the last one not born at a bridge.
Its limit exists (`LowsConverge`, `P964.source_near`). Names: the parent is unique by `P1483.names_ev`, `finite_inj` and the last clause of `finiteMosaicAdmissible`; the limit
addresses are prefixes of each other. Suppose the limit is 0. Deepest address first: given `above` and the source number, `ChainLaw` and `PathGeneric` with c = minus the rest say
that the minima of the last path cancel except d times both starting lengths; by `EqualLows` they cancel at the finite sizes up to constants (`rim_ev`: the two starting
lengths are `rimLen - 2`). The first clause of `ChainLaw` kills the coefficient of the source (a child which is not fresh has source 0: `P1513.fresh_persist`). What is left is d times
the length of the child, that is a difference of two side minima of the parent at its designated jump (`step_lengths` and `lengthStep` for a bridge): a reading at the parent, shorter
line. For fixed marks there are countably many readings; Fubini over the marks by `LowMeasurable`. -/
def Gap7 : Prop := LowsConverge → EqualLows → PathGeneric → ChainLaw → LowMeasurable → SeenTame false

/-- Ring cuts. Idea: collect in a reading the terms which use the neutral mark number k. By `MarksSeparate` (part of `finiteMosaicAdmissible`) this mark cuts only one ring and
no clock, so these are e times ONE number: `⌊N t⌋` at the caller, or `innerBefore . ⌊N t⌋` at the disk inside (never both on one line of bridges; central ring: blue only at `[]`,
red only at `[0]`). After division by the scale it tends to t times the size of the ring, which is positive (`SliceBalance`, `P1311.ring_limit`, `P1311.chunk_limit` in P1311Coords,
`P1374.Base.ring`, `blue`). The rest does not depend on the coordinate k of the marks, and t has a law without atoms: so if the limit of the whole is 0 then e = 0. Remove the marks
one after the other; what is left is a reading of `Seen false`. Fubini in one coordinate of `seedsLaw`; the finite readings are measurable (`P1115.admissible_measurable`,
`P1160.quiet_ae` and `P1644.mark_null` for the marks). -/
def Gap8 : Prop := SeenTame false → SeenTame true

/-- **`P965.Gap4`** from the pieces. Its premise `LevelsSharp` (proved: `P1644.Gap3_of`) is not used. -/
theorem Gap4_plan (hT : CriticalFK.S48.TreeExists) (hF : CriticalFK.S48.FanTheorem) (h1 : Gap1) (h2 : Gap2) (h3 : Gap3) (h4 : Gap4)
    (h5 : Gap5) (h6 : Gap6) (h7 : Gap7) (h8 : Gap8) : CriticalFK.P965.Gap4 :=
  fun _ => places_of hT hF (h8 (h7 h1 (equal_of hT hF h1) (h4 h3 h2) (h6 h5) h2))

#print axioms Gap4_plan
end CriticalFK.P1645
