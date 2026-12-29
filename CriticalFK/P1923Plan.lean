import CriticalFK.P1923Main

/-! P1923: THE PLAN for `H22.Gap5` (perimeters follow the scales). The assembly `P1923Main.sizes_of` is proved, and so is the
name of the birth (`P1923Birth.birth_name`). Which designated jump cuts off which child is not syntax of the code; it is read from
the numbers of large jumps in the sweeps (Gap3), these numbers fix the matching (Gap4, Gap5, Gap6). -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal BigOperators
namespace CriticalFK.P1923
open I01 P1402

/-- LINEAR FORMS HAVE NO ATOM AT 0. {lin = 0} is closed, but the weak limit gives upper bounds for open sets only: show
that the mass of {|lin| < ε} under the reference has limsup → 0 for ε → 0. The first coordinates of a key are integers in the fibre
of the block rows (`completionFiber`) with Gaussian weights at scale P. If w does not vanish on the kernel of the block rows, the slab
meets the fibre in at most C ε P^d points of mass C P^(-d). If it does, lin is a form of the block rows, which have a bounded density
at scale P. Both halves exist for the forms of P1754: `P1754Null.slab_mass`, `form_small`, `P1754Full.off_full`, `P1754Total.fibre_exists`,
`P1754.atom_mass`, `P1406.rows_tight`; the same argument is `P1752.SpreadOuter`; open sets: `P1402.open_mass`. -/
def Gap1 : Prop := OnScales fun c _ P => ∀ w : Fin c.firsts → ℝ, w ≠ 0 → ∀ R₀ : Measure ChartScales,
  S03.WeakLimit (fun j => (completedReferenceLaw c (P j)).map (keyScales c (P j))) R₀ → R₀ {s | lin c w s = 0} = 0

/-- NO JUMP AT A CUTOFF, NONE AT THE END. Openness: a path has finitely many jumps beyond κ·blue/2 up to the time
dur + 1 (`P1153Jump.finite_big`), jumps of near paths are near (`P1153Jump.jump_near`, `P1790Jump.leap_near`), and by right continuity
none lies in (dur, dur+η]. Null set: for fixed first coordinates and duration n of a sweep the word is iid steps with prescribed endpoint
(`nuisanceMass`, `localReferenceFiber`). One step in the window |size/P - κ·blue| < ε has mass ≤ C ε/P² under the step law, there are
≤ C P² steps, and the endpoint costs a bounded factor (≤ C/P² against ≥ c/P², `P1427.Gap2_of`, `P1426.Gap1_of`,
`P1297.rawWords_endpoint_sum`); so the window has mass ≤ C ε. A large step among the last η P² steps has mass ≤ C η. Short durations:
`P1431.short_blocks`, `P1430.Gap5_of`. Then ε, η → 0 on open sets (`P1402.open_mass`). -/
def Gap2 : Prop := OnScales fun c _ P => IsOpen (Calm c) ∧ ∀ R₀ : Measure ChartScales,
  S03.WeakLimit (fun j => (completedReferenceLaw c (P j)).map (keyScales c (P j))) R₀ →
    R₀ ({s | lin c (centralForm c) s ≠ 0} \ Calm c) = 0

/-- THE NUMBERS OF LARGE JUMPS ARE LOCALLY CONSTANT. N s i κ up = number of pairs
(side, t) with t ≤ s.2.1 i and leap > κ·blue (up) or < -κ·blue (down) of path i. `keyScales` gives the path `stepWordPath P (keyWord c k i)`:
move number l is its jump at time (l+1)/peelingTime, of size z.2/P, on the side z.1 (`P163StepJumps.floor_path_jump`, `P1560Jumps`);
the last one lies at the duration. Near s the jumps beyond κ·blue - η correspond one to one, with near sizes and times (`P1153Jump`,
`P1790Jump.leap_near`, `P1880Rank`). Since s is calm, no size is within η of κ·blue, and θ/P is within C P^(-1/4) of κ·blue. The same
correspondence for a near s' gives the first claim. -/
def Gap3 : Prop := OnScales fun c _ P => ∃ N : ChartScales → ℕ → ℚ → Bool → ℕ, ∀ s ∈ Calm c, 0 < lin c (centralForm c) s →
  ∀ i < c.key.schema.sweeps, ∀ κ ∈ cutoffs c, ∀ up : Bool, (∀ᶠ s' in 𝓝 s, N s' i κ up = N s i κ up) ∧
    ∀ C : ℝ, ∃ V, IsOpen V ∧ s ∈ V ∧ ∀ᶠ j in atTop, ∀ k, keyScales c (P j) k ∈ V → ∀ θ : ℝ,
      |θ - κ * (P j * lin c (centralForm c) (keyScales c (P j) k))| ≤ C * P j ^ (3/4 : ℝ) →
        bigMoves (keyWord c k i) up θ = N s i κ up

/-- EVERY CHILD LEAVES AT A DESIGNATED JUMP. b has a caller (`Closed` gives a terminal of b,
`P865.caller_of`), so childStep x b = some l (`P1597.childStep_child`, `P1596.child_exists`). The parent a has a terminal, and the steps before it
are covered by sweeps and designated jumps of a (`NoGap`, going back from the terminal). The darts of b are removed from a at step l
(`P872.At`); they belong to the terminal of b or to pieces below b. If l lay in a sweep or behind the terminal of a, they would lie in two
pieces with disjoint cells (`Adm.apart`): the argument of `P865.birth_step`, whose chain `Served` is used only for this covering. So l is
the first step of a designated jump. J b is the number of this request. -/
def Gap4 : Prop := ∀ c : FiniteChartCode, c.Separable → ∀ P : ℝ, 1 < P → ∀ m x, H22.Whole c P m x → ∃ J, Cuts c P m x J

/-- THE NUMBERS OF LARGE JUMPS FIX THE MATCHING. First the order of the pieces is syntax: go back
from `.beforeJump j`. The sweep which ends there begins at `.start`; or at a mark, where by `Linked` and the markAxis clause of `marksHaveShape`
a sweep of the same caller ends; or at `.afterJump i`, and then by `Tight` a sweep ends at `.beforeJump i'`, i' the same step as i, so by `Apart`
i' = i or i' ∈ `P1752.ringOf` i (`P1752.mem_ringOf`); two bridges at one step are the only coincidence which is not syntax. Never
`.beforeJump` (sweeps have positive length and are apart from jumps). So lists S, D of requests, equal for both charts, cover the steps
before j, each once (an inductive relation like `P865.Chained`, with one more rule for the slices of a ring; compare `P865.chain_ledger`).
Hence the number of large steps before j is the sum of `sweepBig` over S and of `jumpBig` over D, equal in both charts; so
the entry with the rank in the name of b (`childStep`, `childName`) is again the first step of request J b. -/
def Gap5 : Prop := ∀ c : FiniteChartCode, c.Separable → ∀ P P' : ℝ, 1 < P → 1 < P' → ∀ m x m' x', H22.Whole c P m x → Apart c P m x →
  H22.Whole c P' m' x' → Apart c P' m' x' →
  (∀ i, ∀ κ ∈ cutoffs c, ∀ up, sweepBig c P m x i κ up = sweepBig c P' m' x' i κ up) →
  (∀ j, ∀ κ ∈ cutoffs c, (jumpBig c P m x j κ ↔ jumpBig c P' m' x' j κ)) →
  ∀ J, Cuts c P m x J → Cuts c P' m' x' J

/-- THE MATCHING IS LOCALLY CONSTANT. W: `centralForm`; for each jump request j and each κ in `cutoffs` (finite) the form
size(j) - κ·central, size = keyForm (.bridge j), outerForm j (face) or the ring sum over `ringOf` (chunk); for two different bridges at one address
the difference of their keyForms. They are not 0: the coordinates stand in schema.first (`P881.key_mem`) and are different, and there is a
central slice (`P552.compilable_realized`, `P865.central_lengths`). Data of s: the numbers N of Gap3 and the signs of the forms in W; J s :=
a choice of J for some chart with these data (Gap4), cut off outside `callers c`, so the range is finite; it depends on the data only, so it is locally
constant. For a whole chart with key near s: palmBlue = P·lin central exactly; a step differs from its move in the word (`P562.raw_key_word`) by
at most P^(3/4)+C (`SidesBalanced`), so `sweepBig` = N s (Gap3 with θ = κ·palmBlue ± this error); `jumpBig` is the sign of the form
(`P1752.ring_length`, `oS_key`); `Apart` by the differences. Gap5 carries J s over from the chosen chart. -/
def Gap6 : Prop := Gap3 → Gap4 → Gap5 → Matching

/-- SIZES AT BIRTH. P·lin of `keyForm K` at the scales of a key is the recorded integer (compare `P1752.oS_key`).
[]: the perimeter is palmBlue = sum of the central outer counts (`P865.central_lengths`, `P874.central_split`). [0]: it is palmRed = sum of
the inner counts, at most (number of slices)·P^(3/4) away (`KeyTypical`, `mosaic_discrepancy`). Other a: the disk detached at `childStep`
(`P1596.child_exists`), with size j for a bridge and runs.sum for a face (`P865.child_size`, as in `P1598Sizes.child_size`); by `Cuts` this is the
event of request J a; bridge: the coordinate itself (`P865.cutAt_eq`); ring: runs.length is the sum over `ringOf` (`P1752.ring_length`), and
|runs.sum - runs.length| ≤ P^(3/4) by `SidesBalanced`. The coefficient: a coordinate of request J a, whose address is a.dropLast ≠ a
(for the two roots a central slice), does not occur in the ledger of a (ranks of different requests differ, `P881.rank_lt`). -/
def Gap7 : Prop := ∀ c : FiniteChartCode, c.Separable → ∃ C : ℝ, ∀ P : ℝ, 1 < P → ∀ m x, H22.Whole c P m x →
  KeyTypical c P (rawChartKey c x P m) → ∀ J, Cuts c P m x J → ∀ a ∈ P1302.callers c,
    (∃ i, birthForm c J a i ≠ 0 ∧ ledgerForm c a i = 0) ∧
    |(P1598.perim x a 0 : ℝ) - P * lin c (birthForm c J a) (keyScales c P (rawChartKey c x P m))| ≤ C * P ^ (3/4 : ℝ)

/-- THE LEDGER OF ONE CALLER. `Closed` gives a terminal of a; all sweeps and jumps of a end before it
(`MosaicPiece.Separate`), and they cover the steps before it (`NoGap`, going back; compare `P1752.clock_place`). So `stopStep` is the step of the
terminal (children of a are designated: Gap4 or its argument) and at most the length of the trace. The perimeter is the sum of the two side lengths up to a
constant. A sweep changes it by its two side changes, which are coordinates; a bridge by -(j+2), a face or ring by runs.length - 2
(`P865.jumpAt_eq`, `sweepAt_eq`; the telescoping is `P865.chain_ledger`); runs.length is the sum of the outer counts of the slices of the ring,
all of them requests at a (`P865.ring_lengths`). `Apart` is needed: two bridges at one step would be counted twice. C = 2·(number of requests)
+ constant. -/
def Gap8 : Prop := ∀ c : FiniteChartCode, c.Separable → ∃ C : ℝ, ∀ P : ℝ, 1 < P → ∀ m x, H22.Whole c P m x →
  Apart c P m x → ∀ a ∈ P1302.callers c, (mosaicCaller x a).isSome ∧
    |(lastPerim c P m x a : ℝ) - P1598.perim x a 0 -
      P * lin c (ledgerForm c a) (keyScales c P (rawChartKey c x P m))| ≤ C

/-- THE PLAN for `H22.Gap5`. -/
theorem Gap5_plan (h1 : CriticalFK.P1923.Gap1) (h2 : CriticalFK.P1923.Gap2) (h3 : CriticalFK.P1923.Gap3)
    (h4 : CriticalFK.P1923.Gap4) (h5 : CriticalFK.P1923.Gap5) (h6 : CriticalFK.P1923.Gap6) (h7 : CriticalFK.P1923.Gap7)
    (h8 : CriticalFK.P1923.Gap8) : CriticalFK.H22.Gap5 :=
  sizes_of h1 h2 (h6 h3 h4 h5) h7 h8

end CriticalFK.P1923
