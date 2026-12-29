import CriticalFK.P1830Near
import CriticalFK.P1830Links
import CriticalFK.P1861

/-! PLAN for `P1831.Gap5'` (the sampler; the history shows the place of the marked link). Route: the mean of a test of the history given the
bare map is `sampler` (Gap1), and in it the marked link is uniform on its loop (`sampler_loops`, proved); along a
subsequence area, loops and size converge (`approach_along`, proved), the chances of the loops converge (Gap2, Gap3), the blue sides
converge (Gap5, Gap6, from the parity rule Gap4), the links of a loop are spread by its length (Gap9); then `sampler` converges to
`limitSampler` of the label (Gap7), which is a Borel function of the label (Gap8). Bounded convergence along subsequences gives
convergence in L¹, uniformly in the event of the bare map. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical BigOperators
namespace CriticalFK.P1830
open I01 P704

/-- Exact, at every stage: given the bare map, the mean of the test G of the history is `sampler`. (That the history is Borel is proved:
`P1861.historyAt_measurable`.) Idea: by `IsSurface` the law of
stage j is `I01.pairLaw` or `I01.exactPalmLaw`: weight `palmWeight` over (sizes) × map with marks × tape × counted flag. The weight does not
read the tape (`P1302.palmWeight_tape`), so Fubini gives for every flag the integral over tape and extra seeds; `P704.Gap4` turns
it into an integral over `coins` and `poolLaw` (`history_eq'`, by `rfl`: the history reads the tape only through `loopSign` and `poolOf`; the place
`startAt` of the flag reads no tape). Both sides get the same normalizing constant; then sum over the flags. The map in Gap4 is measurable by
`P659.loopSign_measurable`, `P1829.pool_measurable`. `sampler` is Borel: countably many maps (`P1861.measurable_pieces`, `P1861.sigma_embedding`); for a fixed map and flag
`freeHistory` is Borel in marks, coins and pool by `P1861.area_measurable`, `side_measurable`, `loop_piece`, `withSign_measurable`, the place by
`P266.point_continuous`; then `StronglyMeasurable.integral_prod_right`. -/
def Gap1 : Prop :=
  P704.Gap4 → ∀ (κ : SurfaceKind) (Ω : Type) [MeasurableSpace Ω] (x : RawSurfaceData Ω), IsSurface κ x →
    ∀ G : P1831.History → ℝ, P1831.IsTest G → (∀ P, Measurable (sampler P G)) ∧
      ∀ j (B : Set Bare), MeasurableSet B → ∫ p in {p : Ω × Pool | bare x j p.1 ∈ B}, G (P1831.historyAt x j p) ∂pooledLaw x =
        ∫ ω in {ω | bare x j ω ∈ B}, sampler (x.primary.scale j) G (bare x j ω) ∂x.primary.law

/-- WINDOW. With probability → 1 no loop of the bare map with at least εP blue links is off `S03.centralWindow` (such loops have weight 0
in `palmWeight`, whatever the label says). Idea: by the second clause of `S03.U3_ring` and the third clause of `S03.U3_ringConcentration` the mean number
of such loops in the UNWEIGHTED map with n edges is at most a power of n times exp(-c √(εP)). Change to the law of stage j: the mass of the bare map
is at most a power of n and P (at most 4n flags, `P659.palmWeight_eq`, f k ≥ c/k³) and the mean mass is at least c > 0 (`P1311.mass_lower`; for exact sizes keep one
range k ~ B(n) in U3_ring). For random size first drop the sizes n ≥ P³: they have small probability, because P²-units of the size converge
(last clause of `RawSurfaceData.SpatialComparison`, `I01.pairAreaUnit`); then sum over n < P³. Law of stage j: `I01.pairLaw`, `I01.exactPalmLaw`. -/
def Gap2 : Prop :=
  ∀ (κ : SurfaceKind) (Ω : Type) [MeasurableSpace Ω] (x : RawSurfaceData Ω), IsSurface κ x → ∀ ε : ℝ, 0 < ε →
    Tendsto (fun j => x.primary.law {ω | ∃ i : Loops (bare x j ω),
      ε * x.primary.scale j ≤ S03.bluePerimeter (ST1.representative (bare x j ω).2.1) i ∧
      ¬ S03.centralWindow (S03.bluePerimeter (ST1.representative (bare x j ω).2.1) i)
        (S03.redPerimeter (ST1.representative (bare x j ω).2.1) i)}) atTop (𝓝 0)

/-- The chances of the loops given the bare map converge to a Borel function q of label and loop, along subsequences. Idea: by
`P659.palmWeight_eq` a loop with k blue and l red links has weight (k+l) · perimeterDensity P k · Z/(4n f k f l); Z/(4n) cancels. With f k ~ C log k / k²
(`S03StatementsAnalytic`, `P1062Asym`), k/l → 1 and k/P → s the weight is g(s) = s⁵ exp(-s-1/s) times a factor of P alone (Gap2: large loops are in the window).
LENGTH: `S09.FullLoopComparison` gives k/B(n) → `S09.intrinsicLength`; size → exp(2h) gives B(n)/P → const · exp h. Pass to the chart of the marks
with `P539.length_moved`; Borel version `P1758.exists_length`. Different loops of the label are different points, so a finite loop near l is the matched one.
TAIL: the chance of all loops of diameter ≤ δ is the chance that the central loop is that small; the central loop converges to a loop of
positive diameter (`x.SpatialComparison`), so it is small, uniformly in j. So 0 < Σ g < ∞ and q = g/Σg. Compare `P1758.Gap1`, the same
limit for the law of the central loop. Outside of the good labels put q = 0. -/
def Gap3 : Prop :=
  Gap2 → ∀ (κ : SurfaceKind) (Ω : Type) [MeasurableSpace Ω] (x : RawSurfaceData Ω), IsSurface κ x → MarksNear x →
    ∃ q : Label × ST3.Loop → ℝ, Measurable q ∧ (∀ p, 0 ≤ q p) ∧ (∀ᵐ ω ∂x.primary.law, IsChance (label .marks x ω) q) ∧
      Along x fun r ω => ChancesTo (x.primary.scale ∘ r) (fun j => bare x (r j) ω) (label .marks x ω) q

/-- The first corner (a primal vertex) of a flag on the loop L; it lies on the blue side of L. -/
def blueCorner {n : ℕ+} (M : ST1.Decorated n) (L : ST1.Interface M.1.val M.2) : ST1.FlagSphere M.1.val :=
  ST1.flagInclusion M.1.val L.out (ST1.triangleCorner 0)

/-- Parity rule for one finite map: "m lies on the blue side of L" and "L lies on the blue side of m" agree if and only if the number of
loops which separate L from m is even. Idea: S(p) = (1 if p is a primal vertex) + number of loops K with p ∈ blueSide K. The two corners 0 and 2 of one
flag t (vertex and face) are on different sides of the loop through t and on the same side of all others (join them inside the triangle), so S
has one parity on all corners; the flags of a connected map are joined by common corners. Compare S at `blueCorner L` and
`blueCorner m`: the terms K = L and K = m are 1 on one side each. The corner 2 of a flag of K is not on the blue side of K: `P84.blueSide_flags`,
`P84.regions` (P84AreaError, P84Region), `P495.sideDomains_twoSides` with `P539.blue_side`; `P539.corner_off`: corners are off all traces. -/
def Gap4 : Prop :=
  ∀ (n : ℕ+) (M : ST1.Decorated n) (L m : ST1.Interface M.1.val M.2), L ≠ m →
    ((blueCorner M m ∈ S03.blueSide M L ↔ blueCorner M L ∈ S03.blueSide M m) ↔
      Even (Finset.univ.filter fun K : ST1.Interface M.1.val M.2 => K ≠ L ∧ K ≠ m ∧
        ¬ (blueCorner M L ∈ S03.blueSide M K ↔ blueCorner M m ∈ S03.blueSide M K)).card)

/-- The loop l separates the loops a and b. -/
def Separates (l a b : ST3.Loop) : Prop := ¬ ∃ s, a.trace ⊆ S08.sideDomain l s ∧ b.trace ⊆ S08.sideDomain l s

/-- SIDES. In the chart `sphere`, for the whole sequence of stages: every loop of the limit has a blue side s, the blue sides of finite loops
near it are this side from some index on, and the blue sides obey the parity rule. Idea: `P539.blue_side`: the placed blue side is one of
the two sides of the placed loop, as soon as it misses ∞. For the CENTRAL loop `P705.blue_bit` (its proof) gives s = false. For another loop use Gap4 with
the central loop: a loop which separates two loops of diameter ≥ ε has diameter ≥ ε' (`P705.small_component`), so by `S09.FullLoopComparison` the separating
loops of the finite map are, from some j on, partners of the separating loops of the limit, and conversely (`P705.mark_side`: a point off the limit loop
stays on its side; loops of the limit are disjoint and compact); so their number is constant. The same with any two loops gives the last
clause. A.e. facts: `P1830.sphere_ae`, `P705.good_marked`, `P1830.comparison_ae`. -/
def Gap5 : Prop :=
  Gap4 → ∀ (κ : SurfaceKind) (Ω : Type) [MeasurableSpace Ω] (x : RawSurfaceData Ω), IsSurface κ x →
    ∀ᵐ ω ∂x.primary.law, ∃ s : ST3.Occurrence (x.sphere ω).1.1.2 → Bool,
      (∀ i (r : ℕ → ℕ), StrictMono r → ∀ (e : ∀ j, Loops (bare x (r j) ω)) (η : ℕ → ST3.ParametrizedLoop),
        (∀ j, Function.Injective (η j) ∧ range (η j) = x.primary.placement ω (r j) ''
          ST1.interfaceTrace (ST1.representative (bare x (r j) ω).2.1).1.val (ST1.representative (bare x (r j) ω).2.1).2 (e j)) →
        Tendsto (fun j => ST3.loopOf (η j)) atTop (𝓝 (ST3.occurrenceLoop i)) →
        ∀ᶠ j in atTop, x.primary.placement ω (r j) '' S03.blueSide (ST1.representative (bare x (r j) ω).2.1) (e j) =
          S08.sideDomain (ST3.loopOf (η j)) (s i)) ∧
      ∀ i k, i ≠ k → (((ST3.occurrenceLoop k).trace ⊆ S08.sideDomain (ST3.occurrenceLoop i) (s i) ↔
          (ST3.occurrenceLoop i).trace ⊆ S08.sideDomain (ST3.occurrenceLoop k) (s k)) ↔
        Even (Nat.card {m // m ≠ i ∧ m ≠ k ∧ Separates (ST3.occurrenceLoop m) (ST3.occurrenceLoop i) (ST3.occurrenceLoop k)}))

/-- COLOURS. The label in the chart of the marks tells the blue sides. Idea: let m be the loop which cuts the area most evenly; it is unique and its
sides have different areas (`P705.DistinctAreas`, `P705.half_area`). Small loops have blue area near 0 or 1, large ones converge by Gap5, so
`P704.mainBlue` converges to the blue area of m, and `P704.mainLimit` is this number: the label tells the blue side of m, and by the
parity rule of Gap5 that of every other loop. This formula is c. It is Borel: list the loops by `P493.enumLoop`; sides are Borel by
`P589.Colours.component_measurable`, `P192.isOpen_jordan_side`; areas and parities are countable expressions. All parts of the formula
except the names `true`/`false` of the sides are invariant under homeomorphisms, and the names change by `P783.moved_sides`. Then pass from the placed to
the uniformized maps: along a subsequence `primaryCoordinate` is uniformly near the normalization (proof of `P1830.approach_of`), `P539.tour_moved`
carries the loops, `P539.blue_side` says that `blueAt` is a side of `ringAt`. -/
def Gap6 : Prop :=
  Gap5 → Gap4 → ∀ (κ : SurfaceKind) (Ω : Type) [MeasurableSpace Ω] (x : RawSurfaceData Ω), IsSurface κ x → MarksNear x →
    ∃ c : Label × ST3.Loop → Bool, Measurable c ∧ Along x fun r ω => BlueTo (fun j => bare x (r j) ω) (label .marks x ω) c

/-- One sequence, no probability: if bare maps converge to a good label, the mean of a test converges. Idea: by `sampler_loops` (P1830Links,
proved) `sampler` is the sum over the loops i of `chanceAt` times the mean over coins, pool and links of i, if i is central
(integrable: `P1861` and G bounded). Take a finite set F of loops of the label with q > 0 and Σ_F q ≥ 1 - δ. The
matching of `ST3.collection_tendsto_iff` gives finite loops e_j(l) → l for l in F, different for different l; their chances converge to q l (`ChancesTo`), so all
other loops have chance ≤ 2δ from some j on. For l in F: the finite loops which are matched with tolerance ε_j → 0 have keys
`physicalLoopKey`, different for different loops; a permutation π_j of ℕ carries them to the numbers `P493.occurrenceIndex` of their partners, and
`coins` does not change under permutations. After it, for every σ, `signedAt` converges to `thin` (`P12.epsilon_dist_le`), the central loop to l, the
restricted area to the area restricted to `sideDomain l (c l)` (`BlueTo`, `P191.side_areas`, `P192.isOpen_jordan_side`; the loop has no area), the size by `Approach`.
So `loopHistory` converges to h = `limitHistory` at every (σ,p). The LINK: the sphere is compact, so G (h_j,w) → G (h,w) uniformly in w, and
`LinksTo` with f = G (h,·) gives `linkMean` → ∫ G (h,w) dm. Bounded convergence gives the mean over (σ,p). -/
def Gap7 : Prop :=
  ∀ (P : ℕ → ℝ) (b : ℕ → Bare) (v : Label) (q : Label × ST3.Loop → ℝ) (c : Label × ST3.Loop → Bool)
    (m : Kernel (Label × ST3.Loop) ST1.Sphere), IsMarkovKernel m → GoodLabel v → Approach P b v →
    (∀ j, massAt (P j) (b j) ≠ 0) → (∀ p, 0 ≤ q p) → IsChance v q → ChancesTo P b v q → BlueTo b v c → LinksTo b v q m →
    ∀ G : P1831.History → ℝ, P1831.IsTest G →
      Tendsto (fun j => sampler (P j) G (b j)) atTop (𝓝 (limitSampler G q c m v))

/-- `limitSampler` is a Borel function of the label. Idea: `P493.measurable_enumLoop`, `P493.measurableSet_enum_present`; (v,l,s,σ,p) ↦ `limitHistory` is Borel in every
coordinate: `thin` is the limit of the finite collections of the loops with number < N
and coin s (`ST3.finiteCollection`; adding one loop is continuous, zero diameter means no loop; see also `P783Loops`, `P1672Match`), the restricted area by its integrals (`P589.Colours.component_measurable`, `Measure.restrict` tested on
continuous functions; `FiniteMeasure` of the compact sphere is metrizable and separable; the Borel sets of the history: `P1832.history_borel`). The inner integral over the place w
of the marked link: `StronglyMeasurable.integral_kernel_prod_right'` for the kernel m (`Kernel.comap`). Then `StronglyMeasurable.integral_prod_right`, and the sum of
nonnegative terms through ℝ≥0∞ (a divergent sum is 0 on both sides). -/
def Gap8 : Prop :=
  ∀ (q : Label × ST3.Loop → ℝ) (c : Label × ST3.Loop → Bool) (m : Kernel (Label × ST3.Loop) ST1.Sphere),
    Measurable q → (∀ p, 0 ≤ q p) → Measurable c → IsMarkovKernel m →
    ∀ G : P1831.History → ℝ, P1831.IsTest G → Measurable (limitSampler G q c m)

/-- LINKS. The links of a finite loop near a loop l of the label are spread by the normalized length measure m (v,l) of l. Idea. (1) Every loop of the map near l is the ring of a caller: the central one (`I01.centralPanel`) or one which a step of a fixed address exposes
(`I01.facePanel`; compare `P1702.Ready.loops`), and l bounds the cell of the fresh child a. Slot number floor(t p) of its rim goes to the point with
label t: for t = a target seed of a the places of the slots lie in the finite cells of the addresses which lead to this target, these cells
converge (`PrimaryCellComparison`, `PrimaryLabels`) and shrink; the label is the length from the touching point as a fraction of the rim (`K13.Visit.label`,
`K13.Visit.Shows`). `P1832.Gap3` is the same for slot 0. (2) The labels of the targets are dense and short pieces of a ring are small (`I01.RingMesh`), so slot
fraction ↦ place converges uniformly to the parametrization of l by length. (3) The links of a ring count both sides, and by
`I01.SliceBalance` in every slice there are nearly equally many of them; so `linkMean` → mean of f by length. (4) This limit is a function of (v,l): the label holds
state and loops, two charts of one side of l differ by a Möbius map of the disk (`P157.move_ae`, idea of `P1832.Gap6`; total length: `P539.length_moved`,
`P1758.exists_length`). Borel: the limit for the loop number n of `P493.enumLoop` is measurable on Ω, and a measurable variable which v determines is a Borel function of v (as in
`P1832.settled_of_exploration`); outside of the good pairs m is a point mass. If the state were not in the label: `P705.StateFromArea_of P1437.sphere_area_input`.
Another way: (1) to (3) for the central loop alone (`K13.freshLaw`: the root point is uniform by length); then every loop of chance ≥ η, since a spread which is wrong there with
probability δ is wrong on the central loop with probability ≥ ηδ. -/
def Gap9 : Prop :=
  ∀ (κ : SurfaceKind) (Ω : Type) [MeasurableSpace Ω] (x : RawSurfaceData Ω), IsSurface κ x → MarksNear x →
    ∀ q : Label × ST3.Loop → ℝ, Measurable q → (∀ p, 0 ≤ q p) → (∀ᵐ ω ∂x.primary.law, IsChance (label .marks x ω) q) →
      (Along x fun r ω => ChancesTo (x.primary.scale ∘ r) (fun j => bare x (r j) ω) (label .marks x ω) q) →
      ∃ m : Kernel (Label × ST3.Loop) ST1.Sphere, IsMarkovKernel m ∧
        Along x fun r ω => LinksTo (fun j => bare x (r j) ω) (label .marks x ω) q m

/-! The assembly. -/

theorem sampler_bounds (P : ℝ) {G : P1831.History → ℝ} (hG : P1831.IsTest G) (b : Bare) : 0 ≤ sampler P G b ∧ sampler P G b ≤ 1 := by
  have hp := coins_probability
  let g (t : ST1.Flag (ST4.size b.1)) : ℝ := ∫ p, G (freeHistory P b t p.1 p.2,startAt b t) ∂coins.prod poolLaw
  have hg (t) : 0 ≤ g t ∧ g t ≤ 1 := by
    refine ⟨integral_nonneg fun p => (hG.2 _).1, ?_⟩
    have := norm_integral_le_of_norm_le_const (μ := coins.prod poolLaw) (C := 1) (f := fun p => G (freeHistory P b t p.1 p.2,startAt b t))
      (Eventually.of_forall fun p => by rw [Real.norm_eq_abs, abs_of_nonneg (hG.2 _).1]; exact (hG.2 _).2)
    simp only [probReal_univ, mul_one] at this
    exact (le_abs_self _).trans this
  have hm : (massAt P b).toReal = ∑ t, (weightAt P b t).toReal := ENNReal.toReal_sum fun t _ => weight_top P b t
  have h0 : 0 ≤ (massAt P b).toReal := ENNReal.toReal_nonneg
  change 0 ≤ (massAt P b).toReal⁻¹ * ∑ t, (weightAt P b t).toReal * g t ∧ (massAt P b).toReal⁻¹ * ∑ t, (weightAt P b t).toReal * g t ≤ 1
  have h1 : 0 ≤ ∑ t, (weightAt P b t).toReal * g t := Finset.sum_nonneg fun t _ => mul_nonneg ENNReal.toReal_nonneg (hg t).1
  have h2 : ∑ t, (weightAt P b t).toReal * g t ≤ (massAt P b).toReal := by
    rw [hm]; exact Finset.sum_le_sum fun t _ => mul_le_of_le_one_right ENNReal.toReal_nonneg (hg t).2
  refine ⟨mul_nonneg (inv_nonneg.2 h0) h1, ?_⟩
  rw [inv_mul_eq_div]
  exact div_le_one_of_le₀ h2 h0

section Assembly
variable (hC : S02.CLE4SphereLaw) (h9 : S08.P5_9) (h1 : Gap1) (h2 : Gap2) (h3 : Gap3) (h4 : Gap4) (h5 : Gap5) (h6 : Gap6)
  (h7 : Gap7) (h8 : Gap8) (h9' : Gap9)
include hC h9 h1 h2 h3 h4 h5 h6 h7 h8 h9'

theorem sampler_at (hF : P704.Gap4) (κ : SurfaceKind) (Ω : Type) [MeasurableSpace Ω] (x : RawSurfaceData Ω) (hx : IsSurface κ x)
    (hn : MarksNear x) : P1831.SamplerAt x (label .marks x) := by
  have hprob := (P589.surface_core κ x hx).1
  have hl := label_measurable hx .marks
  have hb := bare_measurable hx
  obtain ⟨q, hq, hq0, hqs, hqa⟩ := h3 h2 κ Ω x hx hn
  obtain ⟨c, hc, hca⟩ := h6 h5 h4 κ Ω x hx hn
  obtain ⟨m, hm, hma⟩ := h9' κ Ω x hx hn q hq hq0 hqs hqa
  intro G hG
  obtain ⟨a2, a3⟩ := h1 hF κ Ω x hx G hG
  have a1 (j) : AEMeasurable (fun p => G (P1831.historyAt x j p)) (pooledLaw x) :=
    (hG.1.measurable.comp (P1861.historyAt_measurable hx j)).aemeasurable
  refine ⟨a1, ?_⟩
  let ψ : Label → ℝ := fun v => max 0 (min 1 (limitSampler G q c m v))
  have hψ : Measurable ψ := measurable_const.max (measurable_const.min (h8 q c m hq hq0 hc hm G hG))
  have hψb (v) : 0 ≤ ψ v ∧ ψ v ≤ 1 := ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  let S : ℕ → Ω → ℝ := fun j ω => sampler (x.primary.scale j) G (bare x j ω)
  have hS (j) : Measurable (S j) := (a2 _).comp (hb j)
  have hSb (j ω) : 0 ≤ S j ω ∧ S j ω ≤ 1 := sampler_bounds _ hG _
  let d : ℕ → Ω → ℝ := fun j ω => |S j ω - ψ (label .marks x ω)|
  have hd (j) : Measurable (d j) := continuous_abs.measurable.comp ((hS j).sub (hψ.comp hl))
  have hdb (j ω) : ‖d j ω‖ ≤ 1 := by
    have u := hSb j ω; have w := hψb (label .marks x ω)
    simp only [d, Real.norm_eq_abs, abs_abs]
    exact abs_le.2 ⟨by linarith, by linarith⟩
  -- convergence in mean, along subsequences
  have key : Tendsto (fun j => ∫ ω, d j ω ∂x.primary.law) atTop (𝓝 0) := by
    refine tendsto_of_subseq_tendsto fun r hr => ?_
    obtain ⟨u, hu, hru⟩ := strictMono_subseq_of_tendsto_atTop hr
    obtain ⟨s, hs, hsa⟩ := ((((approach_along hx hn).and hqa fun r s ω hs h => h.sub hs).and hca
      fun r s ω hs h => ⟨h.1.sub hs, h.2.sub hs⟩).and hma
      fun r s ω hs h => ⟨⟨h.1.1.sub hs, h.1.2.sub hs⟩, h.2.sub hs⟩) (r ∘ u) hru
    refine ⟨u ∘ s, ?_⟩
    have hlim : ∀ᵐ ω ∂x.primary.law, Tendsto (fun j => d (r (u (s j))) ω) atTop (𝓝 0) := by
      filter_upwards [hsa, good_ae hC h9 hx, mass_ae hx, hqs] with ω ⟨⟨⟨e1, e2⟩, e3⟩, e7⟩ e4 e5 e6
      have lim := h7 _ _ _ q c m hm e4 e1 (fun j => e5 _) hq0 e6 e2 e3 e7 G hG
      have hv : ψ (label .marks x ω) = limitSampler G q c m (label .marks x ω) := by
        have b1 := ge_of_tendsto' lim fun j => (sampler_bounds _ hG _).1
        have b2 := le_of_tendsto' lim fun j => (sampler_bounds _ hG _).2
        simp only [ψ, min_eq_right b2, max_eq_right b1]
      have h10 := (lim.sub_const (ψ (label .marks x ω))).abs
      rw [hv, sub_self, abs_zero, ← hv] at h10
      exact h10
    have := tendsto_integral_of_dominated_convergence (μ := x.primary.law) (F := fun j ω => d (r (u (s j))) ω) (f := fun _ => 0)
      (fun _ => 1) (fun j => (hd _).aestronglyMeasurable) (integrable_const 1) (fun j => Eventually.of_forall (hdb _)) hlim
    simpa using this
  refine ⟨ψ, hψ, hψb, fun ε hε => ?_⟩
  filter_upwards [key.eventually (ge_mem_nhds hε)] with j hj B hB
  have hP : IsProbabilityMeasure (pooledLaw x) := by unfold pooledLaw; infer_instance
  have i1 : Integrable (fun p => G (P1831.historyAt x j p)) (pooledLaw x) :=
    Integrable.of_bound (a1 j).aestronglyMeasurable 1 (Eventually.of_forall fun p => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hG.2 _).1]; exact (hG.2 _).2)
  have hψl : Measurable fun ω => ψ (label .marks x ω) := hψ.comp hl
  have i2 : Integrable (fun ω => ψ (label .marks x ω)) x.primary.law :=
    Integrable.of_bound hψl.aestronglyMeasurable 1 (Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hψb _).1]; exact (hψb _).2)
  have e : x.primary.law = (pooledLaw x).map Prod.fst := by rw [pooledLaw, Measure.map_fst_prod]; simp
  have i2' : Integrable (fun p : Ω × Pool => ψ (label .marks x p.1)) (pooledLaw x) := by
    have i : Integrable (fun ω => ψ (label .marks x ω)) ((pooledLaw x).map Prod.fst) := by rw [← e]; exact i2
    exact i.comp_measurable measurable_fst
  have i3 : Integrable (S j) x.primary.law := Integrable.of_bound (hS j).aestronglyMeasurable 1 (Eventually.of_forall fun ω => by
    rw [Real.norm_eq_abs, abs_of_nonneg (hSb _ _).1]; exact (hSb _ _).2)
  have hBm : MeasurableSet {ω | bare x j ω ∈ B} := hb j hB
  have m1 : ∫ p in {p : Ω × Pool | bare x j p.1 ∈ B}, ψ (label .marks x p.1) ∂pooledLaw x =
      ∫ ω in {ω | bare x j ω ∈ B}, ψ (label .marks x ω) ∂x.primary.law := by
    conv_rhs => rw [e]
    exact (setIntegral_map hBm hψl.aestronglyMeasurable measurable_fst.aemeasurable).symm
  rw [integral_sub i1.integrableOn i2'.integrableOn, a3 j B hB, m1, ← integral_sub i3.integrableOn i2.integrableOn]
  calc _ ≤ ∫ ω in {ω | bare x j ω ∈ B}, d j ω ∂x.primary.law := abs_integral_le_integral_abs
    _ ≤ ∫ ω, d j ω ∂x.primary.law := setIntegral_le_integral
        (Integrable.of_bound (hd j).aestronglyMeasurable 1 (Eventually.of_forall (hdb j))) (Eventually.of_forall fun ω => abs_nonneg _)
    _ ≤ ε := hj

end Assembly

/-- **`P1831.Gap5'`** from the nine gaps and two named steps. -/
theorem Gap5_plan (hC : CriticalFK.S02.CLE4SphereLaw) (h9 : CriticalFK.S08.P5_9) (h1 : CriticalFK.P1830.Gap1) (h2 : CriticalFK.P1830.Gap2)
    (h3 : CriticalFK.P1830.Gap3) (h4 : CriticalFK.P1830.Gap4) (h5 : CriticalFK.P1830.Gap5) (h6 : CriticalFK.P1830.Gap6)
    (h7 : CriticalFK.P1830.Gap7) (h8 : CriticalFK.P1830.Gap8) (h9' : CriticalFK.P1830.Gap9) : CriticalFK.P1831.Gap5' :=
  fun hF _ _ _ _ κ Ω _ x hx hn => sampler_at hC h9 h1 h2 h3 h4 h5 h6 h7 h8 h9' hF κ Ω x hx hn

end CriticalFK.P1830
