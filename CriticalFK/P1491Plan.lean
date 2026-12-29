import CriticalFK.P1491Labels
import CriticalFK.P1491Assembly

/-! P1491, plan: `P579.GapMain` and `P579.GapHelper` from five pieces. Proved in the files `P1491*`: the passage from sequences to one constant (`tight`),
all connected sets of the finite maps (`main_sep`, `start_sep`), the arcs of the rim (`Follows.arcs`), the law of the disk in use (`inner_law`), the
assembly (`main_of`, `helper_of`). -/
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped Classical ENNReal NNReal BigOperators
namespace CriticalFK.P1491
open I01 P579

/-- LABELS OF THE FRONTIERS IN THE FRAME OF ONE DISK. `Both` = the estimates of `P1172` and `LabelFine` (`P1491Labels`) in the SAME frame.
Proof. Copy `P1172.near_coupled` and `P1172.dart_coupled` (`P1172Plan`) with `Both` in place of `FineAt DartFine Φ (modulus Φ)`; the pieces of `P1172` are proved
(`P1418.Gap1_of`, `P1419.Gap2_of`, `P1420.Gap3_of`, sweeps and rings), `S48.FanMesh` may be a hypothesis. New: (1) `near_with` (`P1172Fan`) for the label clause at the root.
By contradiction along a subsequence with steps `i n`, occurrences `o n`: `i n / time → t < lifetime`, the two side lengths converge to the state before or after `t`
(`PathNearLate`, as in `P490Contour`), so `S48.Proposed` holds, and the clause on occurrences of `S48.IsLevelMap` (`P489.LevelMap_of`) gives the place; `FramesFollow`
passes to the frame, `P490.LevelLifts_of` and small flags from the origin of a side to its cell. (2) The event is null-measurable (`P1172.dart_events` is the model): conditions
are open, so `t`, `h` may be rational and `post = true`, by the continuity of the label map in `S09.D5_B` (`P183.D5_B_of`). (3) Monotone in `ε`: `labelFine_mono`. -/
def GapLabels : Prop :=
  ∀ (Ω Z : Type) [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace Z] [StandardBorelSpace Z] (T : S48.TreeSpace Ω) (Φ : S48.FanSpace T Z),
    S48.IsFan Φ → Φ.start = none → P660.DiskCoupled Φ (Both Φ)

/-- EVENTS WHICH DO NOT GET SMALL CONTAIN SAMPLES WITH A CONVERGING EXPLORATION (`Caught`, `Traced` in `P1491Defs`).
Proof. (1) `H19.paired_fst`: the sphere has at most the ordinary law with dyadic perimeter, which is absolutely continuous with respect to the mixed pair with bounded density on most
of its mass (`P659Weights`, `P1490`, `P1491Average`). `P660.placed` with `X = Both Φ` couples a subsequence almost surely, in one placement; the chart with the area marks
converges uniformly: `I01.P8_5_surface` (or `ST4` normalisation with the area clause of `Placement`). (2) The main part, target and coins of the second coordinate have the law of the
exploration of the red (blue) disk with its own source and target: finite translation as in `P1490`, `P655`, `S48.CallerExplores`. (3) Reverse Fatou gives a point in infinitely
many `B n`; for arbitrary sets replace `B n` by the closure in the marks for a fixed map (`P502.sigma_measurableSet`), then move the marks back by
`P266.uniformization_jointly_continuous`. (4) The clauses of `Traced`: `disc`, `rim`, `kid`, `mesh` from the frame, `others`, `late`, `exposed` from `DartFine` (`P1172Defs`), `labels` from
`LabelFine` by compactness of `(t, post, h)` and `S09.D5_B`, `geometry` as in `P661Path`. -/
def GapLevel : Prop := GapLabels → ∀ (red : Bool) (d : ℕ) (e : PassageCase) (δ : TargetedDesign), e.Valid d → δ.Valid → Caught red e δ

/-- MAIN EXPLORATION, LIMIT OF NEAR AND FAR PIECES. No probability: one sequence of regular samples with `Traced`. Find a subsequence, the jump `j` of the disk in use, `N`, `F`.
Proof. (1) `base / r`, the cuts, the label and the step `A` converge. `A` lies outside the outer cuts (`I01.buffersOf`, entries 0 to 2). Its child has perimeter above `20 D P`, so by
`others` it is a fixed jump; the survivor is excluded in the same way when there is a helper. (2) `F` = closure of trunk and children outside the outer cuts, rim arcs of the disk
in use beyond `(D - v) P`, and the rim of the whole disk (not for `initialWall`). `N` = closure of trunk and children inside the inner cut, the bands, the arc within `4 v P`. The
protected half may dip below the label inside the retained block, so join `N` in the interior of the polygon at the earlier outer cut minus the closed polygon at the
later one (connected by Janiszewski, `P212Pair`). (3) Disjoint: a common point is a contact (`S07.ExactContacts` and `S09.LabelInput` in `S48.StepGeometry`; labels: `S09.D5_B`, `S09.U5_B_transmission`), and the
record separates them: dips below `-10 D P` before the outer cut, clearance `exterior` on the protected half. (4) `RimFacts`, `wall`, `near_cell`: exact, from
`Drawing`; the pieces are unions of closed flags and edges. Helpers: `Traced.follows_kid`, `Follows.arcs`, `piece_jordan`. -/
def GapMainLimit : Prop := MainLimit

/-- INNER EXPLORATION, LIMIT OF ITS BEGINNING AND ITS END (`StartSets`), drawn as the MAIN exploration of a partner sample. No probability.
Proof. `N` = closure of trunk and children up to `helperInner`, the bands and the rim arc within `4 v P` of the label; the source is within `v P / 10` of the label and the path oscillates
less than `v P / 5` (`I01.targetedBuffered`), so these sets lie at labels within `4 v P` and contain the start of the trunk, which joins them. `F` = closure of trunk and children after
`helperOuterCut` with the survivor, connected by the trunk; it reaches the rim, at the dips below `-10 D P` of the helper block of `RegularRecord` or at the target. Disjoint, and away from
the arcs, because the labels within `6 v P` are consumed before the outer cut (contacts as in the main limit: `S07.ExactContacts`, `S09.D5_B`, `S09.U5_B_transmission`). The cells
come from `Drawing`. Translate the record of `y` to the exploration of `w` by `IsCore` (`P1491Core.core_iff`). Helpers: `Traced.follows_whole`, `Follows.arcs`. -/
def GapStartLimit : Prop := StartLimit

/-- TWO CHARTS OF THE DISK IN USE (`Compare` in `P1491Goals`). No limit of explorations: only separation is carried from the chart `h'` to the chart `h`.
Proof. (1) `IsCore`: the cell of the disk in use and the whole cell of the partner are the same decorated disk up to the root; by `Drawing` and the uniqueness of splittings the pieces
(`nearHelper`, `farHelper`, arcs) correspond (`P489.join_unique`, `P489.attach_unique`, `P489.run_unique` in `P489Only`; `P1492Sample`). (2) The correspondence of the interiors is conformal, `h` and `h'` are
conformal charts. Let two points `x ∈ N`, `x' ∈ F` be close under `h`. Among the circles round `h x` with radii between `√ε` and `ε` one has a short `h'`-image of its part in the disk
(length and area, Wolff; proof in `IGBlueprint/Lib/N11_4Modulus.lean`, `wolff_semicircle`). (3) This set `S` cuts off a part `U` which is small under `h`; by `Disc` and `Follows` no eighth of the
rim lies in `U`, and `N`, which contains the arc within `4 v P`, does not. Then `F`, or the part of `N` in `U`, is joined in `U` to a set of `h'`-diameter `≥ c`, and `LongRim` gives another one outside, against
`Wide`. (4) The same for `N` and the rim beyond `6 v P`, and for the arc within `6 v P` and `F`. -/
def GapCompare : Prop := Compare

/-- Main exploration. -/
theorem GapMain_plan (h1 : CriticalFK.P1491.GapLabels) (h2 : CriticalFK.P1491.GapLevel) (h3 : CriticalFK.P1491.GapMainLimit) :
    CriticalFK.P579.GapMain :=
  fun hd red d e δ he hδ => main_of hd (h2 h1) h3 red d e δ he hδ

/-- Inner exploration. -/
theorem GapHelper_plan (h1 : CriticalFK.P1491.GapLabels) (h2 : CriticalFK.P1491.GapLevel) (h3 : CriticalFK.P1491.GapMainLimit)
    (h4 : CriticalFK.P1491.GapStartLimit) (h5 : CriticalFK.P1491.GapCompare) : CriticalFK.P579.GapHelper :=
  fun hd red d e δ he hh hδ => helper_of hd (h2 h1) h3 h4 (inner_law hd (h2 h1) h3) h5 red d e δ he hh hδ

end CriticalFK.P1491
