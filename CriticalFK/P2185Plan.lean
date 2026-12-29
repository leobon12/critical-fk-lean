import CriticalFK.P2185Sits
import CriticalFK.P2185Generic

/-! PLAN for `P2114.Gap2` (the trunk lands on the rings): eight pieces which do not use each other, and the assembly (`Gap2_plan`).
Proved already: everything on one surface (`land_of`: landings, source and target from `Quiet`, `Meets`), the measurability and the step from one path to all callers (`generic_ae`), the induction over the origin of a slot (`sits_of`, `meets_of`).
Left: gaps 1 to 3 are probability (two on ONE path of the split, one on the tree), gaps 4 to 8 are the way of one slot through the finite maps. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2185
open I01 S07 P598 P1645 P2114 P2067

/-- THE WAY TO A LANDING HAS A DENSITY (`JumpLaw`, P2185Law). For a null set Z: the start of a side is not in Z, and S(τ) - S(0) is not in Z for any jump time τ before the end. Idea: the start is L·u or L·(1-u) with u uniform (`uniformSplitLaw` is the mixture of
`cornerLaw (u,1-u)`; use `P1644.ae_mix` as in `P2186.split_miss`). For one raw symmetric Cauchy path (`P1644.IsC`) take a rational q in (0,τ): past and future of q are independent (`P1644.split_ae`, `P1676.after`, `shift_at`), w(q) has a density (the law of one increment, see the proof of `P1644.value_ne`), and
w(τ) = w(q) + (shifted path at τ-q), w(q) is independent of the countable set of shifted jump values, so it misses Z minus this set (a null set) almost surely.
Then to the corner path before its end by `P149.corner_prefix_avoids`, and to `limPath` by scaling: copy `P2186.raw_miss`, `corner_miss`, `split_miss`. Null-measurable by projection: `land_null` in P2185Law, `MoT.Pf.S18_N7m.nullMeasurableSet_proj`. -/
def Gap1 : Prop := JumpLaw

/-- A LANDING IS NEW (`NewLaw`, P2185Law). After a jump at τ before the end, a side has a value which it did not have before, neither as a value nor as a left limit. Idea: for one raw symmetric Cauchy path (`P1644.IsC`) take a rational q with u < q < τ. Past and
future of q are independent (`P1644.split_ae`). The range of the past {h | Val w u h for some u ≤ q} has Lebesgue measure 0 almost surely: each level c ≠ 0 is missed almost surely (`P1644.avoid_level`), then Fubini with a null-measurable set (`P1644.ae_swap`,
`meas_Val`, `MoT.Pf.S18_N7m.nullMeasurableSet_proj`). The value w(τ) = w(q) + (shifted path at τ-q) (`P1676.shift_at`): the shifted path is independent of the past, and its jump values y are countably many. Every single y + w(q) lies in the null set of the past with
probability 0, if y has a density: this holds for the first value of the shifted path after a rational q' in (q,τ), as w(τ) - w(q) = (w(q') - w(q)) + (path shifted by q' at τ-q'), where w(q') - w(q) has a density and is independent of the past of q and of the future of q'.
Then to the corner path by `P149.corner_prefix_avoids`, to the split by `P1644.ae_mix`, to `limPath` by `Dil`: copy `P2186.corner_miss`, `split_miss`. The set is null-measurable: `new_null` in P2185Law. -/
def Gap2 : Prop := NewLaw

/-- THE EXCEPTIONAL POSITIONS ARE COVERED (`Covered`, P2185Law; `Bad` in P2185Defs). For every address there is a Borel set N of (what is above, position), null for (law of what is above) x Lebesgue, which contains almost surely all exceptional positions of the rim. Idea:
induct over the address (`P964.name_induction`, or over the list a). Root: N = {0, length}. Child: with the path w and the source of the parent (both are in `above`), let N' be all positions r = 0, r = length, and r = `onKid s (w(τ-)) (w(τ)) H` for a jump time τ of w and a
level H which is a value of the side s at a time u ≤ τ, or H = `fall s L T r'` with (above the parent, r') in N; use all jump times τ, not the one of the child, so no ranks are needed; for the source of the parent take both 0 and the number `sources` (`source_or`). N' is
null-measurable (projection over τ, u, r': `MoT.Pf.S18_N7m.nullMeasurableSet_proj`, `P1644.meas_Val`, `meas_J`, `meas_side`); its sections are null: countably many jump times (`P1311`, `P1676Jump`), affine images of null sets, and the range of a side is null by
`P2186.caller_miss` (every level is missed) with Fubini (`P1644.ae_swap`). A measurable superset of the same measure is the Borel set (`toMeasurable`). `above` is almost everywhere measurable: `ChainLaw` = `P1679.Gap6_of hT hF P1678.Gap5_of`. Length of the parent =
sum of the sides at 0; a birth is a jump: `P2066.Facts.jump_of`, `jump_left` in P2185Exist. Named steps: S48.TreeExists, S48.FanTheorem. -/
def Gap3 : Prop := Covered

/-- THE RINGS (`Rings`, P2185Sits). At the rims of the two roots and of the disk inside a ring, the edge at the position r is near the point of `ringPath` with the fraction which belongs to r. Idea: `run_close` (P2185Ring) does the analysis: edges over the outer base o are near
`ringPath … (o/outer)`; needed is only which outer base an edge of the rim lies over. Inside a ring: the step of the birth and its panel by `P2137.step_of_born`, the `RingRun` by `P1867.Seen.face_run` (as in `P2137.step_run`); `P1480.slot_over` gives the outer base, and the
proof of `P1480.entry_over` its fraction, up to the balance `Seen.slice` (copy it with a slot of the boundary instead of a label). The side s is left exactly if `turned` is true: `P1480.face_side`, `Seen.bits`; then `onRing` is the formula of `P965.FacePlaces` (`P1646.face_places`).
Blue root: `P2137.central_run` and `P1646.central_places` (outer list = boundary of [] in order); red root: the same with `innerBefore` and the balance of the central ring, read backwards. From the list `interface` to `P1312.Lies`: `P1312.panel_label`, `central_label`.
Continuity of `ringPath`: `ring_cont` in P2185Land. Samples: `P1860.fit_ae` gives `Fit` and `Seen`. Named steps: S48.TreeExists, S48.FanTheorem. -/
def Gap4 : Prop := OnSamples fun x ω => ∀ D V, Toured (surfaceInput x ω) D V → Rings x ω D V

/-- OLD SLOTS STAY (`Olds`, P2185Sits). If the edges of the rim of b near the position r are near q, then so are the slots of the side s near the height `fall s L T r`, just before the jump at τ, when the side stays above this height up to then. Idea: the first frame in places of the
rim is `P1649.Start` (`left`, `right`: height g is the place T-1-g or T+1+g modulo the length); T/scale converges to `aimOf` (`P1680.rim_lim`, `source_lim`, `P1644.lim_flat` at time 0), and r is not the target and not an end, so the map from heights to places is continuous at r.
A slot stays at its height while the side is longer: `P1649.On.old`, `On.val` step by step, or `P1649Own`, `P1649Slots`; that the finite side is longer than H + δ at all steps up to I j follows from H < `lowLim` by `P1644.mn_limit`, `lim_before`, `P1674`, `P1675`
(`LowsConverge`). The states `mosaicState` of these files are the `requestState` of b by `P1640.name_exists` (every tree address has a mosaic name) and `P874`, `P1311.trace_same`. Samples: `P1860.fit_ae`; `P2114.Kid` gives the jump, `P2137.step_of_born` the step.
Named steps: S48.TreeExists, S48.FanTheorem. -/
def Gap5 : Prop := OnSamples fun x ω => Olds x ω

/-- NEW SLOTS OF A RING (`News`, P2185Sits). A ring m is born on the side s at ρ, and the side stays above S(ρ) - c·M up to the bridge at τ > ρ; then the slots near this height just before τ are near the point c of `ringPath` of the ring. Idea: `run_close` (P2185Ring) for the panel of
the step of the ring (`RingRun` from `P1867.Seen.face_run` as in `P2137.step_run`, step by `P2137.step_of_born`): edges over the outer base o are near `ringPath … (o/outer)`. After the face step the boundary slot number r-1 is the outer base r (left) or outer-1-r (right), so
on both sides the outer base o has the height (length of the side) - o up to a constant: `P1646.face_places` (`P965.FacePlaces`), `P1648.ring_state`, `P1649Slice.side_place`, `P1648.slot_place`; to `P1312.Lies` by `P1312.panel_label`. outer/scale tends to M (`RingRun.outer`,
`P1374.kid_pos`), the length after the step to S(ρ) (`P1644.lim_after`). Then the slot stays at its height until τ: `P1649.On.old`, `P1644.mn_limit`, `lim_before`, `P1674`, `P1675`. Names by `P1640.name_exists`. The side of the finite step is s: `P1644.one_side`, `still`,
`P1480.face_side`. Continuity of `ringPath`: `ring_cont` in P2185Land. Samples: `P1860.fit_ae`. Named steps: S48.TreeExists, S48.FanTheorem. -/
def Gap6 : Prop := OnSamples fun x ω => ∀ D V, Toured (surfaceInput x ω) D V → News x ω D V

/-- THE RIM OF A BRIDGE CHILD IS A PIECE OF THE SIDE (`Births`, P2185Sits). If the slots of the side s near the height H just before the jump at τ are near q, and H is between the heights after and before the jump, then the edges of the rim of the child near the position `onKid` are near q.
Idea: `P2137.step_of_born` gives the step number I j of the jump (it satisfies `P1374.At`, which `Held` asks for) and the child as `detachedCaller`; its sign false makes the step a bridge (`P1153.Matched.kind`, `P1481.jump_isFace`), on the side s (`P1644.one_side`, `still`).
The boundary of the child in heights of the parent is `P1649.bridgeList_get` with `bridge_frame` (left: height = length - 1 - place, right: length - k + place), also `P1649.child_rel`; the lengths before and after the step divided by the scale converge to `valAt … (τ,false)` and
S(τ): `P1644.lim_before`, `lim_after`. State before the step: `P1479.state_before`. No low values are needed. Samples: `P1860.fit_ae`. Named steps: S48.TreeExists, S48.FanTheorem. -/
def Gap7 : Prop := OnSamples fun x ω => Births x ω

/-- FROM THE RIM TO THE CELL (`Cells`, P2185Sits). If the edges of the rim of the finite callers b at the positions near r converge to q, with r strictly between 0 and the length, then q is in the limit cell `core .marks` of b. Idea: for late stages there is a position i with i/scale near r
(boundary length / scale tends to `perimOf`: `P1860`, `P1374.kid_cell`, `P1680.rim_lim`; the finite caller exists: `P1374.present`, `P872.present_ae`). The edge at i lies in the closed finite cell `finitePrimaryCell` (a boundary slot is a dart of the disk: `P1312.mem_boundary`;
`P1860Point.list_point` has this for the listed targets), and all points of finite cells are near the limit cell (`P1860.Fit.cells`). So q has distance 0 from the image of the limit cell under the frame (uniform continuity of `frame`, as in `run_near`), which is `core` and is
closed: `P2067.Toured.nodes` and its proof, `P1860Chain`, `P598.core`, `K13.placed`. Samples: `P1860.fit_ae`, and one exploration from `K13.HasExploration` if `core` = image of `placed` is taken from `Toured`. Named steps: S48.TreeExists, S48.FanTheorem. -/
def Gap8 : Prop := OnSamples fun x ω => Cells x ω

/-- **`P2114.Gap2` from the eight pieces.** -/
theorem Gap2_plan (hT : CriticalFK.S48.TreeExists) (hF : CriticalFK.S48.FanTheorem) (h1 : CriticalFK.P2185.Gap1) (h2 : CriticalFK.P2185.Gap2) (h3 : CriticalFK.P2185.Gap3) (h4 : CriticalFK.P2185.Gap4) (h5 : CriticalFK.P2185.Gap5) (h6 : CriticalFK.P2185.Gap6)
    (h7 : CriticalFK.P2185.Gap7) (h8 : CriticalFK.P2185.Gap8) : CriticalFK.P2114.Gap2 := by
  intro κ Ω _ x hx he
  filter_upwards [quiet_ae hT hF hx he, generic_ae hT hF h1 h2 h3 κ Ω x hx he, h4 κ Ω x hx he, h5 κ Ω x hx he, h6 κ Ω x hx he, h7 κ Ω x hx he, h8 κ Ω x hx he] with ω a1 a2 b1 b2 b3 b4 b5 D V T
  have Q := a1 a2
  exact land_of Q T (meets_of Q.facts Q.perim' (b1 D V T) b2 (b3 D V T) b4 b5)

end CriticalFK.P2185
