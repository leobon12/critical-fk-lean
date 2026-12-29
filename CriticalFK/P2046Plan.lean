import CriticalFK.P2046Late

/-! P2046: PLAN of `P1856.Gap2` (places in a disk). The other pieces do not depend on them.

Idea. A TABLE h is a finite list of addresses below the entry, each with a window for the size of the caller (so its birth is found in the finite exploration
without counting) and with one rational ball for each stretch of time between the births of its listed children. `Gives x h c s B`: the finite exploration of
the caller c finds the ball B for the side s. The rule explores the raw filling (`CapGives`). An entry which goes on with an old list of targets needs its
labels: a GUIDE has rational approximations of finitely many of them. Whether table and guide are right is a condition `Shown`, `Guided` on the mode, the tree and
the places of the entry in the signature (`Look`), so everything is said at almost every sample, for large sizes (`Late`).

Proved: the rule is Borel (`P2046Measure`); one size (`P2046Goals`); hits of tiles are Borel (`P2046Spot`); mode, tree and places are read from the marked
input, for codes without `HasReservoir` (`P2046Read`); the condition on hints is Borel and free of units (`P2046See`, `P2046Units`); from samples to charts
(`P2046Secure`); an entry with empty tree is absent for large sizes, and the assembly (`P2046Late`). -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2046
open I01 P1856

/-- PLACES IN THE RAW BLOCK. Deterministic. The filling
number e is `(blockDisks A)[e]` of the raw atom (`P1340.actualDisk_iff`, `P1340.diskAt_mem`, `P1295.blockDisk_mem`); so `fill` reads the last two parts of `flat`. The
places: a terminal piece lists the sides of its own disk (n' = n); a sweep lists for each step the active side (one), the ring (`runWord` of the step: `runs.sum + runs.length` places), then
the darts of the child, so the place of the child number k is a sum of numbers of the raw word. Which piece of the block is the terminal or the sweep number i: order of the kinds in
the group, equal for equal numbers of local types (`P1856.sameLocal_of_number`, `P1996.kind_same`, `P1996.terminal_same`, `P1996.grouped_of`, `P1118.terminal_group`). Define `pos d e` by choice
of one scene with data d and prove that every other scene agrees. Triangles of one disk lie in no other piece and at no other place: `PiecesDisjoint`, `Separate` in `finiteMosaicAdmissible`,
`P1480Side`, `P660Darts`. -/
def Gap1 : Prop := ∃ (fill : Data → ℕ → Option S08.Filling) (pos : Data → ℕ → Slots), ReadsSlots fill pos

/-- THE CAP SHOWS THE SAME BALLS. For every size (countably many null sets): the exploration of the joined sphere over the filling of the entry d, with the tape of the disk and
the mode of d, runs like the exploration in the map; so `At` is the same on both sides, by induction on its depth. The relation of the two explorations is there: `P1589Rel.Rel`
(`Rel.trace`, `Rel.target`), `P1589Tree` (`detached_rel`, `fresh_rel`), `P1589Copy` (`fresh_child`, `old_rel`), `P1589Entry` (`entry_target`, `entry_elig`, `entry_good`, `cap_direction`), `P659`
(`EventRel`, `StateRel`, `DiskRel`, `Marked`, `Across`), `P1557.side_data`; `P1291.capped_across`. `Mate` and `Glued` need the ring: transport of `facePanel` along `EventRel` (`P1589`, `P659`). Almost surely only for one reason:
the eligible slots of an old list are exactly the slots hit by some label (`P1589.entry_elig`, seeds dense). -/
def Gap2 : Prop := Base → ∀ (C : Case) (e : ℕ), ∀ᵐ s ∂allChartMeasure C.x.primary C.c, Late C e s Copies

/-- APPROXIMATE LABELS DO AS WELL. If the entry is fresh, the modes differ only in parts which `entryCaller` and `entryTape` do not read (the sign bits converge: `P1772.cut_limit`; bits of terminals: `terminalSign`).
If not: both explorations in the cap have the same filling and tape and differ in the list of targets. For a row r whose callers all continue the old list (`Old`) both take the first label which is still on the rim: the same
number j (`Guided.seen`, `apart`, `close`; labels of the nodes converge: `P1772.cut_limit`, `P1468`, `P1825.Spread`); an approximate label stands at an eligible slot (`Guided.between`, the old part of a rim is an interval). The two
targets are at distance ≤ g.2.2 P₀ along the rim, and up to the birth of the last listed child both arcs from the active slot to the target have length ≥ 2 g.2.2 P₀ (`Guided.room`), so no step separates them: the traces agree up to there, also sides and states. `At` reads
nothing later: `stepOf` finds the births (`Shown.window`), `cuts` and `Stays` read only these steps. A listed child which starts afresh is the same caller in both. Tools: `P1822.Links`, `P1819.Track`, `P1471.Rope`, `P1294` (`FirstLabel`), `P1786`. -/
def Gap3 : Prop := Base → ∀ (C : Case) (e : ℕ) (h : Table) (g : Guide), ∀ᵐ s ∂allChartMeasure C.x.primary C.c,
  Shown h (Case.look C e s) → Guided h g (Case.look C e s) → Late C e s (Follows h g)

/-- EVERY TRIANGLE GETS A BALL. Induction from the leaves of the table to the root, for all sides of the disk of a listed caller c. For large sizes every listed caller is there with positive perimeter and `stepOf` finds the births of its listed
children, at different steps (`Shown.window`; perimeters of all children converge and those of high rank are small: `P1772.cut_limit`, `P1160.Good`, `P1484`); so the number of listed births is one less than the number of balls (`Shown.balls`). A side s of c: either all listed steps leave it (first case of `At`); or let l be the first listed step after which it is gone. It is
not in the disk before l, or glued by l (second case), or in the disk which l cuts off, or on the ring (third case): this partition is `EmbeddedBridge` (`BridgeDart`) and `FacePanelIdentification` (`FaceDart`): `P660Darts`, `P1480Side`, `P1159.labels_ring`. On a ring go to the next inner base
(there is one, since the listed child has positive perimeter: `runs.sum`), `faceBase`. -/
def Gap4 : Prop := Base → ∀ (C : Case) (e : ℕ) (h : Table), ∀ᵐ s ∂allChartMeasure C.x.primary C.c,
  Shown h (Case.look C e s) → Late C e s (Covered h)

/-- THE BALLS ARE RIGHT. By compactness there are finitely many rows and balls; for each ball B and each stretch of a listed caller a: the sides which are taken off (or glued) in this stretch lie within 2 r of the centre, for large sizes. A side which is taken off at the step m lies near the tip at the step m, or in the disk or on the ring of this step. In every
short piece of time there is a birth of a child of small rank (jump times are dense), it is not listed, and its cell converges into its places, which lie in the closed ball (`Shown.inside`, `Before`; upper limits: `P1587.limitCells`, `P1822.cell_nodes`, `P1471.cell_limit`); short parts of the exploration are small (`ExplorationMesh`: `SweepMesh`, `EndMesh` after the last
listed birth, `RingMesh`, `SliceBalance` for `Mate`), children of high rank too (`S12.L7_2_mesh_exact`). Read in the chart: `gaugeMap` and `Case.move` are uniformly continuous. The seam of a triangle: tiles are small. Tools: `P1587Shown`, `P1587Schedule`, `P1484` (`window_hit`, `survivor_hit`), `P1772Sweep`. If it gets longer than 600 lines, cut off the ring (`Mate`: distance of a ring
triangle to its rim edge tends to 0, one statement for all requests). -/
def Gap5 : Prop := Base → ∀ (C : Case) (e : ℕ) (h : Table), ∀ᵐ s ∂allChartMeasure C.x.primary C.c,
  Shown h (Case.look C e s) → Late C e s (Right h)

/-- FINE TABLES EXIST. In the limit alone. Let ε = 1/(4(n+1)), a little less. List first all callers below the entry whose limit cell has diameter ≥ ε in the chart (finitely many: `S12.L7_2_mesh_exact`, `P1471.Spot.mesh`, closed under parents), then for each listed a finitely many more children, so that between two listed births the union of the
places of the other children has diameter < ε: the exploration of a is uniformly continuous in time (`SweepMesh`, `EndMesh`), and births are dense in time (`P1374.jump_kid`, `P1822.positive_kid`). A new child is a leaf with one ball if its cell is small; so the procedure ends. Windows: the perimeters of the children of a are
different and tend to 0 (files `P1295*`, `P1783.areas_equal`; `P1294.Births`, ranks are strict), balls: rational balls which contain a compact set of diameter < ε in the interior. For absent children `nodePerim` = 0 and no places. -/
def Gap6 : Prop := Base → ∀ (C : Case) (e n : ℕ), ∀ᵐ s ∂allChartMeasure C.x.primary C.c, (Case.look C e s).2.1 [] ≠ .inl () →
  ∃ h, Shown h (Case.look C e s) ∧ ∀ r ∈ h, ∀ B ∈ r.2.2, (4 * B.2.2 : ℝ) ≤ 1 / (n + 1)

/-- GUIDES EXIST. In the limit alone; nothing to do for a fresh entry (empty list, tolerance 1). Else: the labels of the entry are distinct, inside (0,1) and dense in one arc (`P1825.Spread`, `Spread.normal`, files `P1825*` with `P1878` to `P1882`; for a fixed block `P1783.facts_recordAt`). Take the list so long that every row with `Old` has a label on the rim (`P1294.Targets`:
`FirstLabel`), then the tolerance δ so small that: the labels in the list are at distance > δ from 0 and 1 (`close`); labels closer than 2δ to one of them have the same fate at every listed old caller (`apart`: a cut takes an interval of the rim, whose ends are no labels: `P1825.Compare`, `P1786`); before each listed birth both sides of the old callers are
≥ 3 δ P₀ (`room`: `P1294.Lifetimes`, the two lengths have a positive lower bound on compact times before the lifetime, `P1160.node_good`). Then choose the rational approximations between two labels (`between`, density). -/
def Gap7 : Prop := Base → ∀ (C : Case) (e : ℕ) (h : Table), ∀ᵐ s ∂allChartMeasure C.x.primary C.c,
  Shown h (Case.look C e s) → ∃ g, Guided h g (Case.look C e s)

/-- **`P1856.Gap2` from the seven pieces.** -/
theorem Gap2_plan (h1 : CriticalFK.P2046.Gap1) (h2 : CriticalFK.P2046.Gap2) (h3 : CriticalFK.P2046.Gap3) (h4 : CriticalFK.P2046.Gap4)
    (h5 : CriticalFK.P2046.Gap5) (h6 : CriticalFK.P2046.Gap6) (h7 : CriticalFK.P2046.Gap7) : CriticalFK.P1856.Gap2 := by
  obtain ⟨fill, pos, hR⟩ := h1
  intro hB e
  refine locates_of hR hB e (fun C h g => ?_) (fun C n => h6 hB C e n) fun C h => h7 hB C e h
  filter_upwards [h2 hB C e, h3 hB C e h g, h4 hB C e h, h5 hB C e h] with s a1 a2 a3 a4 b1 b2
  exact ⟨a1, a2 b1 b2, a3 b1, a4 b1⟩

end CriticalFK.P2046
#print axioms CriticalFK.P2046.Gap2_plan
