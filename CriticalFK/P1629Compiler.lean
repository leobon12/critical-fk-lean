import CriticalFK.P1629Limits
import CriticalFK.P1629Relations
import CriticalFK.P1629Links
import CriticalFK.P1629Supply
import CriticalFK.P1629Leaf
import CriticalFK.P1629Form
import CriticalFK.P1629Core
import CriticalFK.P1629Path
import CriticalFK.P1629Spread
import CriticalFK.P865Start
import CriticalFK.P965Final
import CriticalFK.P1733
import CriticalFK.P1735
import CriticalFK.P1736
import CriticalFK.P1737
import CriticalFK.P1738Final

/-! P1629: PLAN for `I01.FiniteChartCompilation`, 14 pieces. One schedule is made at the start (pieces 1 to 3) and never changed; what the
later steps need of it is read from its text (`NormalQ`, proved: `syntax_of`), so it holds for every realization of the code, also with holes or other births.
The rows compile by pieces 4 to 10; independence and `Absorbs` cost null sets of marks only (pieces 11 to 14). Proved: the central ring and the fine charts
(`supplies`), the core of a slice (`coreSupply_of`), the nested paths (`pathSupply_of`), `leafSlot_of`, `free_of`, `null_rows`, `absorbs_null`, `ringSpread_of`.
Pieces 11 and 13 use the running plans P1335 and P1158 under their own names; `P1682.Gap2` is the running plan P1734. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal
namespace CriticalFK.P1629
open I01 P873 P865
open P872 (Cut InteriorSeeds ringBlock)

/-- SMALL NODES, BRIDGES ONLY. A chart of a present caller whose cuts are all `.jump false r` (no ring, no time) and which keeps finitely many given
bridge children. Idea: each `i ∈ I` is a jump of the limit path (`P1374.Base.req`, `P1374.jump_selected`); take one cutoff κ below all their sizes which is no
size of a jump (`P1153.cutoff_exists`) and ALL bridge jumps above κ, in the order of time. Copy `node_supply` (P1629Supply); its input is `P873.nodeCuts_of`
(P873Bundle), `P873.keyedSteps`, `P1153.stabilize`, `P874.node_limit`; κ' is the cutoff in units of the blue perimeter (`P1374.blue_same`). No cell has to be small,
so the clause of `CutsGood` on the sizes between two cuts is not available and not needed: `P873.keyedSteps` does not use it (split it off).
`I = ∅` gives `cuts = []`. Exact size: `P1629Unit`. -/
def Gap1 : Prop := ∀ (Ω : Type) [MeasurableSpace Ω] (p : PrimaryData Ω), P1630.Extr p → ∀ᵐ ω ∂p.law, BridgeSupply p ω

/-- EVERY ARC OF A RIM HAS A PART WHICH ONE BRIDGE TAKES OFF. Idea: seen from the target, an arc on the left (right) side is an interval `[u, v]` of heights,
`0 < u < v`. The running minimum of the side length passes through it by jumps only, because the coordinates of the limit path are Cauchy processes, whose descending ladder process has
no drift; so some jump goes from a height `h > u'` to `h' < h` with `[h', h] ∩ (u, v)` of positive length, and the slots between are lost by this one bridge, on the
parent rim, hence on the rim of the child. Arcs which end at the target: infinitely many minima accumulate there at the end of the life. If source or target cut the arc, take a part of it.
In the limit path: `P1644Corner.fan_typ`, `P1644Raw` (how a typical statement for the raw Cauchy path is moved to every node), `P1644.exact_has` for exact size, `F10RecordsBound`, `F10WeakRecords`
(records of a Cauchy path). Finite side: `P1336.side_ev`, `P1374.At.size`, `P1644Steps.lim_before`, `lim_after`, `P799.bridgeBoundaries_of`. A ring takes no old slot
(`P961.face_child_new`). -/
def Gap2 : Prop := CriticalFK.S48.TreeExists → CriticalFK.S48.FanTheorem →
  ∀ (Ω : Type) [MeasurableSpace Ω] (p : PrimaryData Ω), P1630.Extr p → ∀ᵐ ω ∂p.law, RimSupply p ω

/-- THE TREE, at one sample, no probability. A path is a sequence `b` of `PathSupply` which starts at the arc of one ring slice (`CoreSupply`; the times of a slice lie in
fixed intervals for all interior seeds, so one window `α < β` serves all marks). Two inductions. (A) A node with finitely many paths and a disk of diameter below δ:
take `BridgeSupply` with `I` = next steps of the paths, and go on until every path has reached its depth; all paths through the node stop at the same depth, so no leaf lies inside of a path. New
paths do not arise. (B) Any node, by induction on the finitely many large present disks below it (`Sample.mesh`): `NodeSupply` with `I` = next steps of the paths; its
rings give new paths, one for every slice. All other children are leaves if they are small. `Escapes`: the point `x` of the path lies in the place of the slice for all marks; if the slice misses `F a`, so
does `x`, and the leaf has diameter below `dist x (F a)`; this depth depends on `F` and not on the marks. Many slots: `ArcAt`.
Admissible and small: `P873.allBlocks_admissible` (P873Bundle), the assembly in P873Tree, `P1629Syntax`, `RingSupply`. -/
def Gap3 : Prop := ∀ (Ω : Type) [MeasurableSpace Ω] (p : PrimaryData Ω) (ω : Ω), Sample p ω → RingSupply p ω → NodeSupply p ω →
  BridgeSupply p ω → PathSupply p ω → CoreSupply p ω → Supply p ω

/-- THE CODE FIXES THE HISTORY (`P866.Steady`). By `Normal` the sweeps and jumps of one caller form a chain in the list of requests, so order and gaplessness (`Gapless`) are read from the
syntax in every realization, also when a bridge with `j = 0` is owned by no piece. Mothers and freshness: the names (`Names`) and `c.key.marks`. Side of a jump: the port of
the paired slot (bridge); for a ring with outer number k ≥ 2 the place of the next active slot, for k = 1 the ranks of the ends of its outer slice.
It is asked on stable codes only; there k tends to infinity. Use `P965Signature` (reading a port signature), `P1629Walk`, `P865Births`, `P865Shape`, `P874Trace`,
`P872Geometry`, `P1648.ring_side`. -/
def Gap4 : Prop := P866.OnStable fun c => Normal c → P866.Steady c

/-- THE CODE FIXES THE LIFTS OF A ROW (`P866.Lifts`). As in `P866.Gap3`: sources, paired slots and targets of explored callers are ends of interfaces, so `c.ports` gives their rank on every
source interface, and the slots of one branch form an interval between such ends. A ring slice has a leaf below it (`Normal.links`), so the root of its child has a rank as well.
A fresh disk which is retained at birth is excluded in `SameLift.lift`. Coincidences of ends which are not forced do not persist: `P965.Gap4_of` (all differences of marks settle, for both kinds of size).
Use `P965Signature`, `P866.values_eq`, `P866.wit_mem`, `P1649Port`, `P1649Loc`. -/
def Gap5 : Prop := P866.OnStable fun c => Normal c → P866.Steady c → P866.Lifts c

/-- THE COMPILER TAKES THE REAL DIRECTION (`P866.Directed`). Text of `P866.Gap4` with `Normal`. Along one lift the consumer position is ± the source position plus a constant, with the sign
of `Row.natural`. If two interfaces have many common slots, the real direction has fewer branches. On typical samples few common slots persist only at the active slot or the two slots of a bridge, at position 0:
this is proved for `P1630.Gap3`. The number of branches is in `c.transports`, so it passes to all realizations. -/
def Gap6 : Prop := P866.OnStable fun c => Normal c → P866.Steady c → P866.Lifts c → P866.Directed c

/-- THE LENGTH LEDGER (`P866.Ledger`), one code, no limit. Go through the requests of a caller in the order of the chain. A sweep adds its two coordinates, a bridge with k slots takes k + 2
from its side, a ring adds the sum of its outer slices minus 2 (`S08.lengthStep`, `P533.step_length`). Bridge steps with j = 0 change a side length by 2 and must be inside of a sweep: this is `Gapless`.
Perimeter at birth: k for a bridge; for a ring the sum of outer plus discrepancy over ALL its slices (`NormalQ`: no ring without all its slices, `P1629Walk`); the central slices for the two roots.
Source: the coordinate `.freshMark` of a fresh caller which is explored, index 0 for a caller which is not fresh. Use `P866.AffineOn.sum`, `P865Affine`, `P865Sums`,
`P865Steps`, `P532Coordinates`. -/
def Gap7 : Prop := ∀ c, Normal c → P866.Steady c → P866.Ledger c

/-- FROM THE SOURCE TO THE FIRST RIM: `P866.Gap6` with `Normal`. The slot lies on the rim of `a` and of no shorter prefix. A central slice: blue rank i has index i, red rank i has index
(l - i) mod l (`P1646.Gap5_of`, `P1681.inner_central`). Inner side of a ring slice: rank i has index (p - i) mod p, the ring on the right is read backwards (`P1629.face_inner`). A sweep or an outer side:
the height above the target is kept (`P866.height_kept`), and the bridge child takes over distance d as index d - 1 or k - d (`P799.bridgeBoundaries_of`). The wrap at index 0 is `SameLift.first`.
Not possible for a slice without a retained neighbour: it has no row. -/
def Gap8 : Prop := ∀ c, Normal c → P866.Steady c → P866.Lifts c → P866.Ledger c → ∀ q : P866.Row, q.In c →
  ∀ a, a <+: q.address c → P866.OnRim c q a → (∀ a', a' <+: a → a' ≠ a → P866.OffRim c q a') →
    P866.AffineOn c fun x P m => P866.rimPos x a (P866.slot c q x P m) - P866.sourcePos c q x P m

/-- FROM RIM TO RIM: `P866.Gap7` with `Normal`. The child number n is cut off by one designated bridge, the same in all realizations (`SameWalk.born`), on the same side. Rim index i has distance
i - s or i - s + p on the left and s - i or s - i + p on the right; `SameLift.lift` decides, this is the wrap around the root. The height is kept until the bridge (`P866.height_kept`), the change of the length is in
`Ledger.before`; then index d - 1 or k - d. A ring child has new slots only (`P961.face_child_new`), and the red root is no child of the blue one. -/
def Gap9 : Prop := ∀ c, Normal c → P866.Steady c → P866.Lifts c → P866.Ledger c → ∀ q : P866.Row, q.In c →
  ∀ a n, a ++ [n] <+: q.address c → P866.OnRim c q a → P866.OnRim c q (a ++ [n]) ∧
    P866.AffineOn c fun x P m => P866.rimPos x (a ++ [n]) (P866.slot c q x P m) - P866.rimPos x a (P866.slot c q x P m)

/-- THE CONSUMER: `P866.Gap8` with `Normal`. Either the slot is on the rim of the consuming caller, or an earlier operation of the same caller made it (sweep: position = distance; outer side of a ring:
r - 1 on the left, k - 1 - r on the right). The height is kept until the consumer, so the distance changes by the change of the length (`Ledger`). The target of a terminal has distance left + 1; both slots of a
bridge have position 0, and `SameLift.head` says which it is. A fresh disk retained at birth is read from its own root (`StartSafe`, proved: `P865.installed`), so there the difference is 0. -/
def Gap10 : Prop := ∀ c, Normal c → P866.StartSafe c → P866.Steady c → P866.Lifts c → P866.Ledger c → ∀ q : P866.Row, q.In c →
  (P866.OnRim c q (q.address c) → P866.AffineOn c fun x P m =>
    P866.consumerPos c q x P m - P866.rimPos x (q.address c) (P866.slot c q x P m)) ∧
  ((∀ a, a <+: q.address c → P866.OffRim c q a) → P866.AffineOn c fun x P m =>
    P866.consumerPos c q x P m - P866.sourcePos c q x P m)

/-- THE DISCREPANCIES SPREAD OUT, RANDOM SIZE (`SpreadFree`, P1629Spread), from the seven facts of the plan P1335. The proof of `P1335.gap2_of_facts` gives probabilities which tend to 0 in both cases; restate it without the last step to "for all large sizes".
Without marks: `whole_case`, `to_rel` and `rare` with a window `δ`; the rings of the chart have both sides in `[δ P, P / δ]` with probability near 1 (cutoffs are positive; `P1311.SliceEstimate_of`; `P1361.Gap1_of`
for the upper side), in place of `window_ev`. With a mark of nonzero coefficient (`mark_case`): move this seed alone; on `Thin (ε P)` a level is taken for a proportion at most `ε / δ` of its places. Ranks are bounded by `bound`,
so the marks have finite measure (`P1302.boundedMarks_finite`). -/
def Gap11 : Prop := P1335.LevelFact → P1335.OrderFact → P1335.RingFact → P1335.NearFact → P1335.SwapFact → P1335.KernelFact → P1335.CentralFact → SpreadFree

/-- THE DISCREPANCIES DO NOT SEE THE INSIDE OF A HOLE (`HoleCoords`, P1629Spread); finite, no law. `P1158.FanLift.mosaic` relates the callers and steps of the two maps outside of the hole. The discrepancy of a slice is
the number of inner minus the number of outer bases of an interval of one ring (`P1335Slice`, `P1335Read`; `P1681.inner_face`, `inner_central`), so it is a function of the list `runs` of a designated face step and of the times; related events have equal steps (`EventLift`).
The hole contains no caller of a request (`P1158.IsHole`), so each designated step is outside of it; the hole may be the disk behind a designated ring only if no request looks into it, and then the
ring itself is still outside. The central ring: both perimeters and the order of its triangles agree (`Outside.start`, `P1158.tree_read`). -/
def Gap12 : Prop := HoleCoords

/-- THE DISCREPANCIES SPREAD OUT, EXACTLY n EDGES (`ExactSpread`, P1629Spread). (1) Without groups (`c` with `groups = []`; the discrepancies read `c.key` only) every stable chart has a hole: some piece contains a present disk which a
step cut off and which contains no caller of a request (`P873.Sample.fill`, `P1514`), and its perimeter is in `[P / M, M P]`; countably many addresses `l` and numbers `M`. (2) For fixed `l`, `M` the probability of
`Tied` with this hole is at most K times the one at random size: proof of `P1734.hole_bound` with `P1158.holeEvent` in place of `Cut`: exchange of the filling (`P1734.swap_bound`, `P1158.swap_of`, `step_event`, `HoleCoords`),
`P1734.volume_bound` (one volume has probability ≤ C / n), `P1161.size_probability`. (3) `SpreadFree`. -/
def Gap13 : Prop := CriticalFK.P1158.Gap1 → CriticalFK.P1158.Gap2 → CriticalFK.P1158.Gap3 → CriticalFK.P1158.Gap4 → CriticalFK.P1158.Gap5 → CriticalFK.P1158.Gap6 → CriticalFK.P1158.Gap7 →
  HoleCoords → SpreadFree → ExactSpread

/-- ALL TRANSPORT AND THRESHOLD ROWS COUNT THEIR SLOTS (`LinksCounted`, P1629Relations): `P1630.Gap3` for all weights which vanish at the slots with a role, not only for the even ones. Go through P1684Read … P1684Many, P1684Wide and replace
`P1630.even` by `Full.zero`, the first part by `Full.reads`; the only new term is at a birth behind a ring: its perimeter has the discrepancy of every slice, with coefficient 1, and the inner slots are counted by it
(`Full.ringDiff`, `inns` in `P1684Ring`). For the terminal rows this change is done: `terminals_full` (P1629Rows). About 400 changed lines. -/
def Gap14 : Prop := LinksCounted

section glue
variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω}

/-- The rows of one code. -/
theorem rows_at (g7 : Gap7) (g8 : Gap8) (g9 : Gap9) (g10 : Gap10) {c : FiniteChartCode} (h : Normal c) (h1 : P866.Steady c)
    (h2 : P866.Lifts c) (h3 : P866.Directed c) : P867.Rows c := by
  have h5 := g7 c h h1
  have hs := P866.startSafe_of P865.installed c
  exact ⟨size_rows h.chains h.names h.links, P866.transportRows_of h3 fun q hq => P866.positions_of h2 hq
    (g10 c h hs h1 h2 h5 q hq).2 (g8 c h h1 h2 h5 q hq) (g9 c h h1 h2 h5 q hq) (g10 c h hs h1 h2 h5 q hq).1⟩

/-- What holds for almost all marks at almost every sample, for all codes at once. -/
structure Typical (p : PrimaryData Ω) {B : ℕ} (b : S12.PrivateBuffers B ST1.Sphere) (ω : Ω) (m : MosaicMarks) : Prop where
  limits : ∀ h, P872.LimitsAt p ω h m
  keys : ∀ h, eventuallyAdmissible p ω h m → ∃ k, ∀ᶠ j in atTop, chartMarkKeys (p.finite j ω) h = k
  types : ∀ h g, eventuallyAdmissible p ω h m → ∃ t, ∀ᶠ j in atTop, P864.boundaryType (finiteChartCode (p.finite j ω) (p.scale j) h m g) = t
  groups : CleanAt p b ω → ∀ h, eventuallyAdmissible p ω h m → ∃ g, ∀ᶠ j in atTop, retentionGroups p b j ω h m = g
  clean : CleanAt p b ω → ∀ h, eventuallyAdmissible p ω h m → ∀ i < (mosaicRequests h).length, ∀ a : Fin B,
    ((limitRetention p b ω h m).pieces i ∩ b.protection a).Nonempty → ((limitRetention p b ω h m).pieces i ∩ interior (b.protection a)).Nonempty
  walk : ∀ c : FiniteChartCode, (∀ᶠ j in atTop, c.Realized (p.finite j ω) (p.scale j) m) → Normal c → P866.Steady c ∧ P866.Lifts c ∧ P866.Directed c
  independent : ∀ c bound, (ω, m) ∈ stableChartEvent p c bound → P867.Rows c → c.Independent
  absorbs : ∀ c bound, P878.Supported p b c bound (ω, m) → (∀ᶠ j in atTop, Free c (p.finite j ω) (p.scale j) m) → c.Absorbs

theorem typical_ae (hT : CriticalFK.S48.TreeExists) (hF : CriticalFK.S48.FanTheorem) (G : MacroPieces) (g4 : Gap4) (g5 : Gap5) (g6 : Gap6) (g11 : RingSpread)
    (hl : Gap14) (hp : IsPrimaryExtraction p ∨ ∃ n, IsUnitPrimaryExtraction n p) (hm : HasMosaicLimits p) {B : ℕ}
    (b : S12.PrivateBuffers B ST1.Sphere) (hb : b.Separated) : ∀ᵐ ω ∂p.law, ∀ᵐ m ∂mosaicMarkLaw, Typical p b ω m := by
  have := P551.seeds_probability
  have : SFinite mosaicMarkLaw := by unfold mosaicMarkLaw; infer_instance
  have hfan : I01.FiniteFanRealization := P505.FiniteFanRealization_of
  have hk := ae_all_iff.2 (keysStable hT hF hfan Ω p hp hm)
  have ht := ae_all_iff.2 fun h => ae_all_iff.2 (boundariesStable_of (P965.Gap4_of hT hF) hfan Ω p hp hm h)
  have hi : ∀ᵐ ω ∂p.law, ∀ᵐ m ∂mosaicMarkLaw, ∀ c bound, (ω, m) ∈ stableChartEvent p c bound → P867.Rows c → c.Independent := by
    refine Measure.ae_ae_of_ae_prod (p := fun z => ∀ c bound, z ∈ stableChartEvent p c bound → P867.Rows c → c.Independent) ?_
    refine ae_all_iff.2 fun c => ae_all_iff.2 fun bound => ?_
    by_cases hc : P867.Rows c ∧ ¬ c.Independent
    · filter_upwards [measure_eq_zero_iff_ae_notMem.1 (null_rows hT hF G g11 hp hm c hc.1 hc.2 bound)] with z hz h
      exact absurd h hz
    · exact .of_forall fun z _ h => by_contra fun h' => hc ⟨h, h'⟩
  have hab : ∀ᵐ ω ∂p.law, ∀ᵐ m ∂mosaicMarkLaw, ∀ c bound, P878.Supported p b c bound (ω, m) →
      (∀ᶠ j in atTop, Free c (p.finite j ω) (p.scale j) m) → c.Absorbs := by
    refine Measure.ae_ae_of_ae_prod (p := fun z => ∀ c bound, P878.Supported p b c bound z →
      (∀ᶠ j in atTop, Free c (p.finite j z.1) (p.scale j) z.2) → c.Absorbs) ?_
    refine ae_all_iff.2 fun c => ae_all_iff.2 fun bound => ?_
    by_cases hc : c.Absorbs
    · exact .of_forall fun z _ _ => hc
    · filter_upwards [measure_eq_zero_iff_ae_notMem.1 (absorbs_null hT hF G g11 hl (extr_of hp hm) b hb c bound hc)] with z hz h1 h2
      exact absurd ⟨h1, h2⟩ hz
  filter_upwards [ae_all_iff.2 hm, hk, ht, P864.ownershipStable_of Ω p hp hm B b hb, g4 Ω p hp hm, g5 Ω p hp hm, g6 Ω p hp hm, hi, hab]
    with ω a1 a2 a3 a4 a0 a5 a6 a7 a8
  have a4' : ∀ᵐ m ∂mosaicMarkLaw, CleanAt p b ω → ∀ h, eventuallyAdmissible p ω h m → ∃ g, ∀ᶠ j in atTop, retentionGroups p b j ω h m = g := by
    by_cases hc : CleanAt p b ω
    · filter_upwards [ae_all_iff.2 (a4 hc)] with m h _ using h
    · exact .of_forall fun m h => absurd h hc
  have a9 : ∀ᵐ m ∂mosaicMarkLaw, CleanAt p b ω → ∀ h, eventuallyAdmissible p ω h m → ∀ i < (mosaicRequests h).length, ∀ a : Fin B,
      ((limitRetention p b ω h m).pieces i ∩ b.protection a).Nonempty → ((limitRetention p b ω h m).pieces i ∩ interior (b.protection a)).Nonempty := by
    by_cases hc : CleanAt p b ω
    · filter_upwards [ae_all_iff.2 hc] with m h _ using h
    · exact .of_forall fun m h => absurd h hc
  filter_upwards [ae_all_iff.2 a1, ae_all_iff.2 a2, ae_all_iff.2 fun h => ae_all_iff.2 (a3 h), a4', a9, a0, a5, a6, a7, a8]
    with m c1 c2 c3 c4 c9 c0 c5 c6 c7 c8
  exact ⟨fun h ha i hi => ⟨(c1 h ha i hi).1, (c1 h ha i hi).2.1⟩, c2, c3, c4, c9,
    fun c hc h1 => ⟨c0 c hc h1, c5 c hc h1 (c0 c hc h1), c6 c hc h1 (c0 c hc h1) (c5 c hc h1 (c0 c hc h1))⟩, c7, c8⟩

/-- One mark: the code of the schedule has all rows, is independent and has free slots. -/
theorem one_mark (g7 : Gap7) (g8 : Gap8) (g9 : Gap9) (g10 : Gap10) {ω : Ω} {B : ℕ} {b : S12.PrivateBuffers B ST1.Sphere}
    (hb : b.Separated) (hcl : CleanAt p b ω) {h : ℕ} {m : MosaicMarks} (T : Typical p b ω m) (hq : NormalQ (mosaicRequests h))
    (ha : eventuallyAdmissible p ω h m) (hfill : ∀ᶠ j in atTop, FilledAt (p.finite j ω) (p.scale j) (mosaicRequests h) m)
    (hE : ∀ i r, (mosaicRequests h)[i]? = some r → r.isChunk = true → Escapes p ω b.protection h m i r)
    (h1 : (limitRetention p b ω h m).Complete b) (h2 : ∀ᶠ j in atTop, (finiteRetention p b j ω h m).Complete b) :
    ∃ c : FiniteChartCode, c.Compilable ∧ c.Absorbs ∧ (limitRetention p b ω h m).Complete b ∧
      (∀ a, b.protection a ⊆ retentionRegion (limitRetention p b ω h m) a) ∧ ∀ᶠ j in atTop,
        (finiteRetention p b j ω h m).Complete b ∧ finiteProtectionCovered p b j ω h m ∧
        c.Realized (p.finite j ω) (p.scale j) m ∧ retainedChartCode p b j ω h m = c := by
  obtain ⟨c, hc⟩ := P864.stable_code p b ω h m ha (T.keys h ha) (T.groups hcl h ha) fun g => T.types h g ha
  have hcov := P537.limitProtectionCovered_of_complete p b ω h m ha h1
  have hall : ∀ᶠ j in atTop, (finiteRetention p b j ω h m).Complete b ∧ finiteProtectionCovered p b j ω h m ∧
      c.Realized (p.finite j ω) (p.scale j) m ∧ retainedChartCode p b j ω h m = c := by
    filter_upwards [ha, h2, hc] with j j1 j2 j3
    exact ⟨j2, P537.finiteProtectionCovered_of_complete p b j ω h m j1 j2, j3⟩
  obtain rfl : c.key.requests = h := by
    obtain ⟨j, -, hj⟩ := hc.exists
    rw [← hj]; rfl
  have hreal : ∀ᶠ j in atTop, c.Realized (p.finite j ω) (p.scale j) m := hc.mono fun _ hj => hj.1
  have hstab : (ω, m) ∈ stableChartEvent p c m.2.sum :=
    hreal.mono fun j hj => ⟨⟨hj.1.1, fun i hi => List.le_sum_of_mem hi⟩, hj⟩
  have hn : Normal c := by
    refine ⟨hq, ?_, ?_⟩
    · obtain ⟨j, j1, j2⟩ := (hreal.and hfill).exists
      exact names_normal hq ⟨_, _, _, j1, j2⟩
    · have hl : ∀ᶠ j in atTop, ∀ (i : ℕ) (r : MosaicRequest), (mosaicRequests c.key.requests)[i]? = some r → isRing r = true →
          ∀ q, (finiteMosaicPieces (p.finite j ω) (p.scale j) c.key.requests m)[i]? = some q → ∃ (t : ℕ) (n : S12.Address) (s : ℕ) (d : _),
            (mosaicRequests c.key.requests)[t]? = some (MosaicRequest.terminal n .start) ∧ Under (child r.address s) n ∧ mosaicCaller (p.finite j ω) n = some d ∧
              0 < (mosaicTrace (p.finite j ω) n).length ∧ ∃ v ∈ P875.sliceLabels q false, v ∈ d.disk.boundary := by
        refine eventually_getElem fun i r hr => ?_
        by_cases hring : isRing r = true
        · obtain ⟨t, n, k1, k2, -, k3⟩ := hE i r hr (by cases r <;> simp_all [isRing, MosaicRequest.isChunk])
          obtain ⟨s, hs⟩ := k2 hring
          filter_upwards [k3 0] with j ⟨d, d1, d2, T, d3, d4⟩ _ q hq'
          obtain ⟨v, hv⟩ := Finset.card_pos.1 d3
          obtain ⟨v1, q', v2, v3⟩ := d4 v hv
          obtain rfl : q = q' := Option.some.inj (hq'.symm.trans v2)
          exact ⟨t, n, s, d, k1, hs, d1, d2, v, v3, v1⟩
        · exact .of_forall fun j h => absurd h hring
      obtain ⟨j, j1, j2⟩ := (hreal.and hl).exists
      exact links_of j1 hq fun i r q hr hring hq' => j2 i r hr hring q hq'
  obtain ⟨w0, w1, w2⟩ := T.walk c hreal hn
  have hR := rows_at g7 g8 g9 g10 hn w0 w1 w2
  have hcomp : c.Compilable := ⟨T.independent c _ hstab hR, P550.rows_of_parts c hR.1 hR.2⟩
  have hfree : ∀ᶠ j in atTop, Free c (p.finite j ω) (p.scale j) m :=
    free_of leafSlot_of hb hq.chainsQ rfl (T.limits _) ha (T.clean hcl _ ha) (hall.mono fun j hj => ⟨hj.1, hj.2.2⟩) hE
  refine ⟨c, hcomp, T.absorbs c _ ⟨hcomp, hstab, h1, hcov, hall.mono fun j hj => ⟨hj.1, hj.2.1, ?_⟩⟩ hfree, h1, hcov, hall⟩
  have := hj.2.2.2
  conv_rhs => rw [← this]
  rfl

end glue

/-- **The compiler of finite charts.** -/
theorem FiniteChartCompilation_plan (hT : CriticalFK.S48.TreeExists) (hF : CriticalFK.S48.FanTheorem)
    (h1 : Gap1) (h2 : Gap2) (h3 : Gap3) (h4 : Gap4) (h5 : Gap5) (h6 : Gap6) (h7 : Gap7) (h8 : Gap8) (h9 : Gap9) (h10 : Gap10) (h11 : Gap11)
    (h12 : Gap12) (h13 : Gap13) (h14 : Gap14) (h0 : CriticalFK.P1682.Gap2)
    (r1 : P1335.LevelFact) (r2 : P1335.OrderFact) (r3 : P1335.RingFact) (r4 : P1335.NearFact) (r5 : P1335.SwapFact) (r6 : P1335.KernelFact) (r7 : P1335.CentralFact)
    (q1 : CriticalFK.P1158.Gap1) (q2 : CriticalFK.P1158.Gap2) (q3 : CriticalFK.P1158.Gap3) (q4 : CriticalFK.P1158.Gap4) (q5 : CriticalFK.P1158.Gap5)
    (q6 : CriticalFK.P1158.Gap6) (q7 : CriticalFK.P1158.Gap7) : CriticalFK.I01.FiniteChartCompilation := by
  have hG : MacroPieces := ⟨CriticalFK.P1733.Gap1_of, h0, CriticalFK.P1735.Gap3_of, CriticalFK.P1736.Gap4_of hT hF, CriticalFK.P1737.Gap5_of hT hF, CriticalFK.P1738.Gap6_of hT hF⟩
  have hf : SpreadFree := h11 r1 r2 r3 r4 r5 r6 r7
  have hR : RingSpread := ringSpread_of hf (h13 q1 q2 q3 q4 q5 q6 q7 h12 hf)
  intro Ω _ p hp hm B b hb
  have he := extr_of hp hm
  obtain ⟨δ, hδ, hmar⟩ := P537.exists_margin hb
  filter_upwards [supplies hp hm, h1 Ω p he, h2 hT hF Ω p he, coreSupply_of hT hF he, typical_ae hT hF hG h4 h5 h6 hR h14 hp hm b hb]
    with ω ⟨hS, r1, r2⟩ r3 r4 r5 hY hcl
  obtain ⟨N, L, L', hN, hL, hL', hu⟩ := h3 Ω p ω hS r1 r2 r3 (pathSupply_of hS r4) r5 (δ / 4) (by positivity) B b.protection fun a => (hb.1 a).2.1.isClosed
  obtain ⟨hQ, hfill⟩ := syntax_of N L L' hN (hL.mono fun _ _ _ _ => trivial) (hL'.mono fun _ _ _ _ => trivial)
  have hreq := requests_code (blocks N L L')
  have hae : ∀ᵐ u ∂seedsLaw, ∃ c : FiniteChartCode, c.Compilable ∧ c.Absorbs ∧
      (limitRetention p b ω (code (blocks N L L')) (u, joinedRanks (blocks N L L'))).Complete b ∧
      (∀ a, b.protection a ⊆ retentionRegion (limitRetention p b ω (code (blocks N L L')) (u, joinedRanks (blocks N L L'))) a) ∧
      ∀ᶠ j in atTop, (finiteRetention p b j ω (code (blocks N L L')) (u, joinedRanks (blocks N L L'))).Complete b ∧
        finiteProtectionCovered p b j ω (code (blocks N L L')) (u, joinedRanks (blocks N L L')) ∧
        c.Realized (p.finite j ω) (p.scale j) (u, joinedRanks (blocks N L L')) ∧
        retainedChartCode p b j ω (code (blocks N L L')) (u, joinedRanks (blocks N L L')) = c := by
    filter_upwards [P872.interior_ae, P872.slice_ae hY (joinedRanks (blocks N L L'))] with u hu0 T
    obtain ⟨u1, u2⟩ := hu u hu0
    have ha : eventuallyAdmissible p ω (code (blocks N L L')) (u, joinedRanks (blocks N L L')) := u1.mono fun _ hj => hj.1
    have hs := P872.smallNear_of_cells hS.flags (T.limits _) hδ ha (u1.mono fun _ hj => hj.2)
    obtain ⟨c1, c2⟩ := (hs.mono (subset_univ _)).complete hb hmar
    refine one_mark h7 h8 h9 h10 hb hcl T (hreq ▸ hQ) ha ?_ (hreq ▸ u2) c1 c2
    rw [hreq]
    filter_upwards [u1, hL.eventually, hL'.eventually] with j j1 j2 j3
    exact hfill _ _ u j2 j3 j1.1
  obtain ⟨E, hE, hpos, H⟩ := P872.support_of_ae (Q := fun m => ∃ c : FiniteChartCode, c.Compilable ∧ c.Absorbs ∧
    (limitRetention p b ω (code (blocks N L L')) m).Complete b ∧
    (∀ a, b.protection a ⊆ retentionRegion (limitRetention p b ω (code (blocks N L L')) m) a) ∧
    ∀ᶠ j in atTop, (finiteRetention p b j ω (code (blocks N L L')) m).Complete b ∧ finiteProtectionCovered p b j ω (code (blocks N L L')) m ∧
      c.Realized (p.finite j ω) (p.scale j) m ∧ retainedChartCode p b j ω (code (blocks N L L')) m = c) (joinedRanks (blocks N L L')) hae
  exact ⟨_, E, hE, hpos, H⟩

end CriticalFK.P1629
#print axioms CriticalFK.P1629.FiniteChartCompilation_plan
