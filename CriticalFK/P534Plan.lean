import CriticalFK.P534Near
import CriticalFK.P534Bare
import CriticalFK.P534Marks
import CriticalFK.P534Surface
import CriticalFK.P534Repair
import CriticalFK.P652

/-! P534: **plan of the early joint extraction.** Eight gaps, independent of each other; everything between them is proved in the files
`P534*.lean`. Gaps 1 to 7 give the statement with the repaired clause on the companion (`SpatialArrayExtractionExistsR_plan`); Gap 8 is needed for the present text only. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P534
open S48 I01 P660 P1698 P1699
open P1637 (Core)

/-- FINITE PARTNERS. Each map of exact size (central loop, cut code, seeds of both sides) gets a length and two fans. Cut the exact sample by
`P1691.view` / `P660.mixedCut_rims` (`Linked`). Draw the length from the perimeter of the first disk by the coupling `P660.length_coupled`, and the
fan of each side from that side alone by the kernel (`condDistrib`) of the coupling in `DiskCoupled`; so in the free pair length and fan of one side
have exactly the law `mixedLength.prod Φ.law`. The one-sided bounds of the exact law by the free law (`P1691.transfer`, `P1691.one_side`,
`P1691.code_bound`, uniform on the windows `P1691.InWindow m`; use them also for sets which read the other perimeter) give `SoftBound` and `Near` on
each side; perimeters outside of a window are rare (`P494.finHalf_bad`, `P494.base_sum`), the word by `P494.word_small`. Model: `P660.mixed_coupled`,
`P660.full_coupled` (P660Pairs). `Close`, `SoftBound`: P534Near. -/
def Gap1 : Prop :=
  ∀ (Ω Z : Type) [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace Z] [StandardBorelSpace Z] (T : TreeSpace Ω) (Φ : FanSpace T Z),
    IsFan Φ → Φ.start = none → ∀ X : Extra Z, DiskCoupled Φ X → ∃ Q : ℕ → Measure (P660.Full × Core Z),
      (∀ᶠ n in atTop, IsProbabilityMeasure (Q n) ∧ (Q n).map (fun x => x.1.1) = exactPalmLaw n (unitScale n)) ∧
      (∀ ε > 0, ∀ᶠ n in atTop, Q n {x | ¬ Close Φ X n ε x} ≤ ENNReal.ofReal ε) ∧
      SoftBound (mixedLength.prod Φ.law) fun n => (Q n).map Prod.snd

/-- SOFT LIMIT (abstract measure theory, no maps). Laws of (sign, length, z, z') whose two marginals (length, z), (length, z') are bounded by `K m + ε`
have a subsequence which converges for ALL Borel readings. Given `f: Z → X`, code `Z` by a Borel injection into a compact metric space (`P1704.exists_code`
or bits) such that the preimages of a countable base of `X` and of a generating family become clopen. Tightness of the lengths from `m`; Prokhorov.
The limit has marginals ≤ K m + ε, first on open sets, then on Borel sets, so it is carried by the image and is ≪ m. The subsequence must not depend on `f`:
take first one code; the values on Borel boxes converge because a Borel set is near a clopen one in `m`, hence uniformly in the marginals; so for every other
code the same limit. Couplings with convergence almost surely: `P1704.transport` (Skorokhod). `SoftTo`: P534Near. -/
def Gap2 : Prop :=
  ∀ (Z : Type) [MeasurableSpace Z] [StandardBorelSpace Z] (m : Measure (ℝ × Z)) [IsProbabilityMeasure m] (ν : ℕ → Measure (Core Z)),
    (∀ j, IsProbabilityMeasure (ν j)) → SoftBound m ν → ∃ (r : ℕ → ℕ) (ν' : Measure (Core Z)), StrictMono r ∧ IsProbabilityMeasure ν' ∧
      (∀ s, ν'.map (fun q => (q.2.1, q.2.2 s)) ≪ m) ∧ SoftTo (ν ∘ r) ν'

/-- LAW OF THE TWO ROOT DISKS. The limit pair has total area one, and its two rooted disks have the same null sets as two independent disks. By `Linked`
the cut code has the law of the exact pairs, and by `Near` (clause `FullWith`: `SpatialNear` and `AreaNear`, that is `ResolvedNear`) both filled disks are near to
`rootsOf Φ` of the partner. On each window of perimeters `S48.ExactPairs` (`P494.ExactPairs_of`, better its form `P494.SeenNear` with
`P494.view_law`, `P494.limitLaw`) couples the same codes, up to a bounded continuous density in the perimeter, with two disks of total area one. Two disks near to one
filling are near to each other (uniqueness as in `P534Determine`, `P1637Determine`, `P661`), so with a reading `f` of the rooted disk into a Polish space in `SoftTo`
both limits have one law on the window; `limitLaw` has a positive density with respect to `twoDisks` on the window which reads the total area only (length and area determine each other
as the whole area is one); let the windows grow. This density is `ψ` in `AreaDensity` (P534Frame). Fields `prob` and `side` of `UnitCore` are given. -/
def Gap3 : Prop :=
  ∀ (Ω Z : Type) [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace Z] [StandardBorelSpace Z] (T : TreeSpace Ω) (Φ : FanSpace T Z),
    IsFan Φ → Φ.start = none → ∀ (X : Extra Z) (n : ℕ → ℕ), StrictMono n → ∀ Q : ℕ → Measure (P660.Full × Core Z), Partners Φ X n Q →
      ∀ ν : Measure (Core Z), IsProbabilityMeasure ν → (∀ s, ν.map (fun q => (q.2.1, q.2.2 s)) ≪ mixedLength.prod Φ.law) →
        SoftTo (fun j => (Q j).map Prod.snd) ν → UnitCore Φ ν ∧ AreaDensity Φ ν

/-- SHORT PIECES FOR EXACT SIZES. `P1311.sliced_likely P1177.Gap6_of` says this for the maps of random size (`pairLaw P`). For exact sizes: the clause for an address
of one side reads this side only, so `P1691.one_side` transfers it on a window of perimeters (finitely many addresses matter for a fixed `ε'`), and perimeters
outside of the window are rare (`P494.finHalf_bad`); the clause `none` reads the ring word only, whose law given the two perimeters is uniform in both laws. Other way:
the size has probability at least a power of `1/n` (`P1161.size_probability`) and the bad event of `P1177`, `P1311Estimate` is smaller than every power. -/
def Gap4 : Prop :=
  ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop, exactPalmLaw n (unitScale n) {x | ¬ P1311.SlicedUpTo ε (unitScale n) x} ≤ ENNReal.ofReal ε

/-- SOURCES ARE FRESH IN THE LIMIT, for each experiment of exact sizes whose labels converge. In the finite map the source seed of a fresh caller at address `a` is
the seed at the key of its disk; it is uniform and independent of the map and of the seeds of the proper prefixes (their disks are larger, so the keys differ):
`P1616Children`, `P1641Tree`, `P1404`, `P660Redraw`. The past coordinates (nodes of the prefixes, perimeter, sign, inherited source at `a`) are limits of
finite ones by `PrimaryLabels`; a caller which is fresh in the limit is fresh in the finite maps from some stage on. Independence passes to almost sure limits
(test with bounded continuous functions). Compare the proof of the clause for random size in `P661Source` and `P599Pull` (`freshSet`, `pastRead`).
`SourceClause`: P534Primary. -/
def Gap5 : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (x : PrimaryData Ω) (n : ℕ → ℕ), IsProbabilityMeasure x.law → Tendsto n atTop atTop →
    x.scale = unitScale ∘ n → (∀ j, Measurable (x.finite j) ∧ x.law.map (x.finite j) = exactPalmLaw (n j) (x.scale j)) →
    Measurable (fun ω => (x.limit ω).tree) → PrimaryLabels x →
    (∀ ω a, (x.limit ω).inherited a = P661.inheritedOf ((x.limit ω).tree a)) → SourceClause x

/-- THE WEIGHT WHICH TAKES THE CENTRAL LOOP AWAY. `x.sphere` has a density `d(S,i)` for `S09.sphereMarkedLaw` (`UnitBare.small`). Put `g(S,i) = 1/(2 H)`, where `H` (a function of the sphere
and one bit) is the sum of `d(S,j)` over the loops `j` of `S` whose bounded side has the same colour as that of `i` (nesting parity). (1) Sphere: sum over `i`; `AreaDensity` with `P1699.records` and
`P623.movedPalm` gives: given the class of the unmarked sphere, loop and colour, `d` = (function of the length of `i`) times (density of the frame of `i`, from the kernel `S` in `Framed`).
So with density `g` the sphere has the law `sphereSamplingLaw`; `g` is proper because both absolute continuities hold. (2) Finite maps: the exact law is `finiteLaw` with density
`W(M)`, the sum of `palmWeight` over the flags of `M` (`P594.exact_eq`, `P1164`); `g` summed over frames and flags gives `1/W` in the limit: the start flag is uniform on its loop and
independent of the seeds, the tree determines the rooted disks, the lengths of large loops converge (`BareSpatial`), small and huge loops are rare (`P494.finHalf_bad`). Total mass one on both
sides turns this into the bound (Scheffé). `Freed`: P534Freed; `Framed`: P534Frame. -/
def Gap6 : Prop :=
  CriticalFK.S08.P5_9 → CriticalFK.S48.LengthAgreement → CriticalFK.S02.CLE4SphereLaw →
    ∀ (Ω : Type) [MeasurableSpace Ω] [StandardBorelSpace Ω] (n : ℕ → ℕ) (x : RawSurfaceData Ω), StrictMono n → UnitBare n x → Framed x →
      ∃ g : S09.SphereMarked → ℝ≥0∞, Freed P1704.meanMarks n x g

/-- THE CENTRAL LOOP IS FORGOTTEN. Take the space of `y` with a uniform number, density `g(y.sphere)`; it is a probability by `Freed.sphere`. By `Freed.finite` the maps without
the flag have the law `finiteLaw` up to an error; along a subsequence with summable errors redraw each stage with small probability so that the law is exact (`P1640`: redraw by total
variation); almost surely only finitely many stages change. Limit: `(y.sphere ω).1`; placement: that of `y`, for a new stage any Borel positive placement (as in `P534Charts`). The clauses of
`IsSpatialExtraction` come from `SpatialComparison`, those of `HasObservationLimits` from `HasSurfaceLimits` in the chart `finite`, those of `HasVariationalLimits` from the
chart `sphere` and `budgetBits` (`P535.VariationalMeasurability_repaired_of`, `P535.budget_D7_3` for the measurability). Companion (repaired clause, P534Repair): `y.restrict r`
(`P542.surface_restrict`, `P542.surfaceLimits_restrict`); the profiles read the tail only, so both records agree; bit and density: `Freed.colour`, with `w` replaced by `1 / w`. -/
def Gap7 : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] [StandardBorelSpace Ω] (n : ℕ → ℕ) (T : ℕ → ℝ) (y : RawSurfaceData Ω) (g : S09.SphereMarked → ℝ≥0∞), StrictMono n → (∀ k, 0 < T k) →
    IsUnitChartExtraction n y → HasSurfaceLimits y (sizeUnits T n) → (∀ᵐ ω ∂y.primary.law, P1382.Settles fun j => budgetBits T (y.primary.finite j ω)) → Freed id n y g →
    ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (x : SpatialData Ω') (r : ℕ → ℕ), StrictMono r ∧ x.index = n ∘ r ∧ IsCoreWith repairedClause x T

/-- PRESENT TEXT ONLY. In the present text the density of the companion reads the sphere only, not the colour bit.
In the companion the point ∞ lies outside of the bounded side of the marked loop, so the frame of the sphere depends on the colour of the loops, while the passage profiles of the
finite maps may see this colour (their paths use primal vertices). The frame of the sphere is a free choice (`P5_18` fixes no conformal coordinate): draw it anew by a Möbius map, for the companion
from a law which depends on loop and colour and has full support outside of the marked loop, for the map without loop from the normalized sum of these laws over the loops of its colour. The two colours
must have the frame law `ST2.Pcrit` in the mean; by the intermediate value theorem the frame laws of the companion can be chosen so. Then the density reads the sphere only. New charts: `P534Charts`; new limits
of the readings along a subsequence: `P534Surface`. -/
def Gap8 : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (T : ℕ → ℝ) (x : SpatialData Ω), (∀ k, 0 < T k) → IsCoreWith repairedClause x T →
    ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (x' : SpatialData Ω') (r : ℕ → ℕ), StrictMono r ∧ x'.index = x.index ∘ r ∧ IsCoreWith presentClause x' T

/-! K15: `core_of` and the two plans stood here. They rested on `Gap3`, which is false as first stated; the surface which they built from nothing would now need the exploration (K13) as well.
The assembly in use is `P1906.SpatialArrayExtractionExistsR_close` (`P1906Close.lean`). -/

end CriticalFK.P534
