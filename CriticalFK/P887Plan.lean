import CriticalFK.P887Final
import CriticalFK.P887Typed

/-! P887: plan. SECOND ROUND: `P597.Gap6` exactly as typed, without the ratio of the scales, from `Gap7` to `Gap10`
and named steps (`Gap6_plan`, last theorem). `Gap1` to `Gap6` belong to the first round (another route, only with the
ratio); they stay because P1625 names them; no goal of this plan uses them.

First round: `I01.L7_21_kernels_actual` and `P597.Gap6` (with the ratio of the scales as a
further hypothesis, `Gap6_repaired`) from six pieces, 7.2 and `ChartsFromInput`.
Definitions of the moves: `P887Moves`. Paper p. 128. -/
namespace CriticalFK.P887
open I01

/-- Free companions of a pair of surfaces of which at least one has exactly n edges. Idea: extract, along ONE common
subsequence of the sizes, free surfaces on the scales of x and of y, with the family F of that subsequence and any cost units
for which `HasSurfaceLimits` holds (raw extraction, then `SurfaceBlockExtractionExists`). The reference limits do not change
(`P596.weak_congr`). For an exact size y the law of (axes, modes, continuations) of a chart with a reservoir is absolutely
continuous with respect to random size: `P1162.local_ac` (same scales; it stands on P594.Gap1 to Gap5, of which Gap2 is
open), and the limit laws along a subsequence are the old ones by uniqueness of weak limits; push forward by the Borel
map `entryData`. If y is free the two limit laws are equal. The case of two free surfaces is excluded. -/
def Gap1 : Prop := Companions

/-- A moved chart code which is used with positive mass is separable and has the same local type. Only the numbers of the
request list change (cutoffs, bands), so kinds, groups, ports, transports, rows and layout are literally those of c. Left:
the compiled rows and the recipe. On a shared sample both codes read the same pieces, so `slotRowValue` and
`chartCoordinates` agree; positive limiting mass gives shared samples whose coordinates span (raw blocks have full support:
P563, `S13.D7_14_raw`), so an affine row of one code is the row of the other (`compiledRow_unique`, `Independent`); then the
clauses of `Separable` and the recipe carry over. See U7_11a and `P553` for the way rows are compiled. -/
def Gap2 : Prop := MovedCodes

/-- Change of the law for one move, an identity at each large size. On `shared` the two charts have the same pieces
(`SamePieces`), hence the same atoms, modes and trees in one unit; the tapes of absent disks have other keys but are fresh in
both laws. `palmWeight` changes by the ratio of `perimeterDensity` (a function of `palmBlue`, bounded in the window e.2) and
by a constant (normalization); `moveMarks` is affine in finitely many uniforms, so its density is a constant times an
indicator. The indicators of `newShared` settle since no limiting jump or perimeter hits a fixed level (`PrimaryLabels`,
`PrimaryRequests`, `ExplorationMesh`); their limits are read from tree and marks. Start from P1157, P1159, P1160. -/
def Gap3 : Prop := MoveDensity

/-- Borel sets and readings on the space of marked maps. Method and most lemmas exist: P1157 (`P594.HoleBorel`, clauses on
`rawChart` and `actualBlockPair`), P551, with `BlockReadoutBorel` and `ChartCutBorel`. New: the reading `readAt`, which is one
chart in its own units, and `shared`: `moveMarks` is Borel, `SamePieces` is a statement about finitely many discrete values
for each size of the map. -/
def Gap4 : Prop := MoveBorel

/-- Countably many moves exhaust. For given cutoffs take u with rational values near r times the cutoff; only finitely
many cutoffs occur in c. A realized chart is shared by u when no jump of the finitely many callers of c has a size between
u(ε) P and ε P', and the bands v contain the stretched marks (`GoodBands`, `peelingTime P'/peelingTime P → r`:
`P314.L7_21_scales_of`). Uniformly in the size the mass is small for: perimeter outside of the window, a jump size within δ of
the level, no rational value in the gap (tightness of the jumps, S08.P5_11; `PrimaryLabels` on the surface y). `Realized` for
the moved code then holds since every clause reads the pieces and the order of the marks. -/
def Gap5 : Prop := MovesExhaust

/-- Passage to the limit. No estimate on maps. (1) For fixed k: `SurfaceBlockLimits` is stable convergence, so bounded weights
which converge almost surely to a function of the marked input can be included (`P594.tendsto_mixed`). (2) Units:
`readAt` in the units of y against `convertRead r` of the reading in the units of x; the distance tends to 0 because P'/P,
the peeling times and the area units have the ratios r, r, r⁻² (`P314Scales`; for the paths `CadlagPath.tendsto_iff_forall_timeChange`).
(3) K → ∞ with the remainder θ: the two sides agree on bounded continuous functions up to ε, first before renumbering the
labels, then under the Borel map which renumbers them; it commutes with `convertEntry`. `L.actual` and the axes give the same
parameter by `ScaleParameterActual`. -/
def Gap6 : Prop := MoveLimit

theorem L7_21_kernels_actual_plan (h1 : Gap1) (h2 : Gap2) (h3 : Gap3) (h4 : Gap4) (h5 : Gap5)
    (h6 : Gap6) (hC : CriticalFK.I01.ChartsFromInput) (hE : CriticalFK.I01.E7_2_embedded_actual) :
    CriticalFK.I01.L7_21_kernels_actual :=
  L7_21_kernels_of h1 h2 h3 h4 h5 h6 hC hE

theorem Gap6_repaired_plan (h1 : Gap1) (h2 : Gap2) (h3 : Gap3) (h4 : Gap4) (h5 : Gap5)
    (h6 : Gap6) (hC : CriticalFK.I01.ChartsFromInput) : CriticalFK.P887.Gap6_repaired :=
  Gap6_repaired_of h1 h2 h3 h4 h5 h6 hC

/-- Free partner of a surface with exactly n edges. Idea: extract a free surface on the scales of y with the family F
(`RawSurfaceExtractionExists`, `SurfaceBlockExtractionExists`) and pass to the common subsequence; the reference laws and the
laws of the entries of y do not change (uniqueness of weak limits, `P596.weak_congr`, `P511.weak_unique`). The entries of y are
dominated by those of the partner on every chart with a reservoir: `P1162.local_ac` (same scales, same bound), pushed
forward by the Borel map `P599.entryData_measurable`. `local_ac` stands on `P594.Gap1` to `Gap5`; only `Gap2` (P1158) had no
proof when this was written. Local family: F along a subsequence. -/
def Gap7 : Prop := FreePartner

/-- Common projector, roots. Two blocks of one local type on two free extractions, any scales, any units r and s: equal
payload and normal modes give the same root shape. This is `P559.Gap5` with two surfaces in place of two copies; the four
coordinates are cut in `P1293Plan` (marks, fresh roots, increments before the end, end). Their proofs are facts on ONE
record with a rule read from payload and mode: start P (u,1-u), P = readout 3, source 0, signs constant for terminals
(readout 0) and those of the mode for sweeps. New: the rule is the same for both surfaces, it commutes with
`convertPayload` (queries have rational times: use `PrefixAgree` up to a larger rational time) and with the renumbering
`normalMode`, `normalTree`. Reuse P1293Root, P1293Lifetime. -/
def Gap8 : Prop := RootShapes

/-- Common projector, nodes below the root. `P1294.shape_eq` is already a statement on two trees recognized from the same
payload and mode by the same rules f and g; the clauses `Recognized` hold on each surface (`P1294.Gap1` to `Gap7`). New: f
and g can be chosen before the extraction (they are explicit formulas: start of the entry, labels swallowed by a jump), and
all eight clauses are covariant under change of units (jump ranks, windows and first labels are free of units) and under the
renumbering of the transmitted labels (order is kept). Fresh entries: `P1294.fresh_joint` on each surface. The number of a
node is the code of its address, the same in both. -/
def Gap9 : Prop := LowerShapes

/-- Common projector, areas. Areas of the root and of all nodes of a fresh entry are read from the payload
(`P1295.limit_root`, `P1295.fresh_equal`); a node of positive perimeter of an inherited entry has the area of the payload
node of the same perimeter (`P1295.limit_match`, no ties: `P1295.Gap5`), perimeter zero has area zero (`P1295.Gap6`). All
are facts on one record, so the proof of `P1295.Gap7_plan` runs with two surfaces; equal perimeters come from a joining with
equal shapes (`Gap9`, or as in `P1295.Gap7_of_shapes`). New: division by r^2 in payload and tree together. -/
def Gap10 : Prop := NodeAreas

/-- `P597.Gap6` as typed. -/
theorem Gap6_plan (h7 : Gap7) (h8 : Gap8) (h9 : Gap9) (h10 : Gap10) (hC : CriticalFK.I01.ChartsFromInput)
    (hR : CriticalFK.I01.L7_15_readers) (hf : CriticalFK.I01.U7_4_factorization_actual)
    (hB : CriticalFK.I01.BlockReadoutBorel) (h16 : CriticalFK.I01.L7_16_actual)
    (hN : CriticalFK.I01.CompletionLimitExists) : CriticalFK.P597.Gap6 :=
  Gap6_typed_of h7 (twins_equal h8 h9 h10) hC hR hf hB h16 hN

end CriticalFK.P887
