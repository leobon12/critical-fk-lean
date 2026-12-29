import CriticalFK.P2114Cuts
import CriticalFK.P2110Close

/-! PLAN for `P2069.Gap5` (marked places have the same order): eight pieces which do not use each other, and the assembly (`Gap5_plan`). Words: `P2114Defs`.
Order of the argument. A reading converges to a place of the tree (4), and two readings with one limit have a bounded difference (5), which `Rigid` settles. So only places with DIFFERENT limits are left. Every place comes from a point of a ring;
rings do not meet (1), the trunk lands on the rings (2), and the sides move down by jumps only (3); hence the places of x are the places of y in the same order (7), and so are the marked places (8). The cuts of y near the exact cut come
from cuts of x (`cuts_near`, proved) which are near those of its marks, and a small move keeps strict orders (6).
Gaps 1 to 6 speak of ONE surface, 7 and 8 are deterministic. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2114
open I01 P701 P1621 P1622 P1998 P1995 P598 P2067 P2069 P2110 P1645

/-- For almost every sample of a surface. -/
def OnSamples (S : ∀ {Ω : Type} [MeasurableSpace Ω], RawSurfaceData Ω → Ω → Prop) : Prop :=
  ∀ (κ : SurfaceKind) (Ω : Type) [MeasurableSpace Ω] (x : RawSurfaceData Ω), IsSurface κ x → K13.HasExploration (inputLaw x) → ∀ᵐ ω ∂x.primary.law, S x ω

/-- For almost every sample of a surface and almost all marks which make the list h of requests admissible. -/
def OnMarks (S : ∀ {Ω : Type} [MeasurableSpace Ω], RawSurfaceData Ω → ℕ → Ω × MosaicMarks → Prop) : Prop :=
  ∀ (κ : SurfaceKind) (Ω : Type) [MeasurableSpace Ω] (x : RawSurfaceData Ω), IsSurface κ x → K13.HasExploration (inputLaw x) → ∀ h : ℕ, ∀ᵐ p ∂x.primary.law.prod mosaicMarkLaw,
    eventuallyAdmissible x.primary p.1 h p.2 → S x h p

/-- The spots which are read at infinitely many stages have limits, and these are places of the tree. -/
def LimitsAt {Ω : Type} [MeasurableSpace Ω] (x : RawSurfaceData Ω) (h : ℕ) (p : Ω × MosaicMarks) : Prop := ∀ (i n : ℕ) (f : Spot) (l : Loc), (∃ᶠ j in atTop, ∃ v, Reads (stages x h p j) f ((stages x h p j).addr i n) l v) →
  ∃ b V, TreeName (surfaceInput x p.1) ((stages x h p 0).addr i n) b ∧ LReads (surfaceInput x p.1) (mosaicRequests h) p.2 (cutsOf (mosaicRequests h) p.2) f b l V ∧
    ∀ ε > 0, ∀ᶠ j in atTop, ∀ v, Reads (stages x h p j) f ((stages x h p j).addr i n) l v → |(v : ℝ) / x.primary.scale j - V| ≤ ε

/-- RINGS DO NOT MEET. The central loop and the loops of all positive callers are pairwise disjoint, and each is run through once. Idea: the rings are the loops of the nested CLE_4 which the exploration D shows; the point c of the ring d is on the frontier of
`core v d` (`P2067.Toured.nodes`, `K13.Realizes`). Two loops of one CLE_4 in a disk do not touch each other or the rim, and loops of one label system are disjoint: S10.U6_1h (last clause), S10.U6_1b, through the bridge from the visits of K13 to
the walls (`K13*`, `P2137Goal`, `P1860Visit`). Once: `embed` is injective on the closed disk (`P223.Fits`, `P231.fits_slot`) and `boundaryLabel` on [0,1) (`P91.cdf_strict`); `P2110.rim_once` is nearly this. Note: both numbers are inner points,
but the disjointness is needed for ALL pairs of addresses at once, which are countably many. Files: P2067Tree, P2110Cells (`Once`), P2137Goal, P1860*, S10StatementsWalls. Named steps: S10.U6_1h, S10.U6_1b, S48.TreeExists, S48.FanTheorem. -/
def Gap1 : Prop := OnSamples fun x ω => ∀ D V, Toured (surfaceInput x ω) D V → Apart (surfaceInput x ω) D V

/-- THE TRUNK LANDS ON THE RINGS (`Land`). At a bridge of the caller b at the time τ the trunk is at the boundary slot of the height S(τ) which is left; this slot is an inner point c of a ring d (almost surely never an end of a ring), so the point of the
trunk is `ringPath d c`. The same for the source (if it is not the root) and for the target. Idea: finite maps. The slot is an edge of the finite map on the rim of the finite ring d; its number there divided by the length converges to c, and edges of a rim
converge to `ringPath` at the limit of their fraction: this is the content of `P2067.Gap3` = `P2137.Gap3_of` (arcs of slices, all marks) and of `P2137Goal.label_point`, `P2137Near.edge_near`, `P2137Arc`. The origin (d,c) of a slot at the finite stage is found by going
back along the path (last time below the level) and up through the bridges, as in `P1649Own`; it has finitely many steps, and converges since the limit path passes the level by a jump. `Only`: `P2067.track_only` for the trunk, `P1860.trunk_end`, `rest_goal` for the target.
The ends c = 0, 1 are excluded as S(τ), the source and the label of the target have no atoms given the rest (`P1645.ChainLaw`, `P1680`). Red root: the rim of [0] is the central ring read backwards (`P965.CentralPlaces`).
Files: P2137*, P2067Tree, P1888Rim, P1887, P1860*, P1645Defs. Named steps: S48.TreeExists, S48.FanTheorem. -/
def Gap2 : Prop := OnSamples fun x ω => ∀ D V, Toured (surfaceInput x ω) D V → Land (surfaceInput x ω) D V

/-- THE SIDES (`Sides`), a statement about the paths of the callers only. Idea: the path of a caller is, up to its end, absolutely continuous to two independent symmetric Cauchy processes from a point of the quadrant (`P1645.ChainLaw`, `P661.limPath`,
`S07.IsRawCauchyLaw`). `arcs`: looked at backwards from a fixed time, a level is passed by a jump for almost every level (the range of the ladder heights has measure 0: `P1676.RawGeneric`, `hit_none`, `after`); for all cuts at once: the slots below
S(t) - ε at the cut t are the slots at a rational time near t. `dips`: the running minimum goes down by jumps only (no creeping: `P1676`, `P114Creep`), from every rational time, hence from every time by right continuity; a jump of the running minimum is a
negative jump, and every jump of a side is the birth of a child: `P2066.Facts.born_of`, `sign`, `one`. `pos`: a side does not hit 0 before the end. Files: P1676*, P1677, P1645Defs, P2066Side, P661. Named steps: S48.TreeExists, S48.FanTheorem. -/
def Gap3 : Prop := OnSamples fun x ω => Sides (surfaceInput x ω)

/-- THE READINGS CONVERGE to the places `LReads`, one surface. If a spot is read at infinitely many stages, its caller has a name b in the tree, and the numbers divided by the scale converge to one V with `LReads … V`. Induct over `P2069.Reads`: `low` is
`P1645.LowsConverge` (proved: P1674, P1675); source, target, length of the rim: `P1311Coords`, `P1311Fan`, `P661`; slices and `inside`: `P1311Coords` (`ring_limit`, `chunk_limit`), `P1867`, with the length of the ring as jump of the side (`P1374.kid_pos`); jumps and
names: `P2110.names_often`, `P2110Stage` (`jump_steps`, `designated_eq`), `P1374.jump_kid`; the numbers `cutsOf` are the marks. Trap: `fall` takes a remainder; it is continuous except at the target, and only the target itself has the limit of the target
(the label of the target has a law without atoms given all other places): so `y ≠ aimOf p` for every other spot, and the target itself is read as the whole length less 1. Files: P1645Defs, P1674*, P1645Places, P1311Coords, P2110Names, P2110Stage, P2110Cells.
Named steps: S48.TreeExists, S48.FanTheorem. -/
def Gap4 : Prop := OnMarks LimitsAt

/-- EQUAL LIMITS, BOUNDED DIFFERENCE, one surface. Two spots which have the same place V in the tree have numbers with a bounded difference. Idea: along the constructors of `P2069.Reads` the difference of the two numbers is an integer combination of
readings `P1645.Seen true` (`P1645Places` does this for `P965.Mark`, whose constructors are nearly the same; `root` and `full` are the constant 0 and a sum of two side minima), so it is `Tame` by `P1645.SeenTame true` (proved: P1677 to P1681): constant from some
size on, or of the order of the scale. The second is impossible, since the limits are equal. The target of a caller which is kept whole (`loose`): it is the only place with its limit; `P1647`, `P1800Side`, `P2113Match` (`not_fresh`). `P965.PlacesSharp` is proved
(`P1645Final`) and gives a difference which is constant or tends to infinity; with `P1645.EqualLows` the second case goes. Files: P1645*, P1674 to P1681, P2113Stage (`first_eq`, `slice_eq`). Named steps: S48.TreeExists, S48.FanTheorem. -/
def Gap5 : Prop := OnMarks fun x h p => ∀ (i n : ℕ) (f f' : Spot) (l : Loc) (b : S12.Address) (V : ℝ), TreeName (surfaceInput x p.1) ((stages x h p 0).addr i n) b →
  LReads (surfaceInput x p.1) (mosaicRequests h) p.2 (cutsOf (mosaicRequests h) p.2) f b l V → LReads (surfaceInput x p.1) (mosaicRequests h) p.2 (cutsOf (mosaicRequests h) p.2) f' b l V →
  ∃ B : ℕ, ∀ᶠ j in atTop, ∀ v v' : ℤ, Reads (stages x h p j) f ((stages x h p j).addr i n) l v → Reads (stages x h p j) f' ((stages x h p j).addr i n) l v' → |v - v'| ≤ B

/-- SMALL MOVES OF THE CUTS KEEP STRICT ORDERS, one surface with typical marks. If the numbers C of the cuts are near those of the marks, two marked places with V < V' keep this order. Idea: up to `stay`, which does not change the number, there are finitely many
different spots at the named callers (`fall` and `born` go down the address, which has a bounded length; at other callers C does not enter). Each is a continuous function of C at the numbers of the marks: a slice is linear in C; a side minimum is continuous in the
times of its cuts, since a typical time is no jump (`P1160.quiet_ae`, `P2103Times`, `TimeOf` for the jumps does not depend on C); `onKid`, `onRing` are linear; `fall` is continuous away from the target, and `y ≠ aimOf p` is a premise of `LReads.fall`. Then take δ for the
least positive difference. Marks which cut different clocks or rings may be moved independently: C has one number for every request and end. Order of ticks: distinct times stay in their order; equal times are one mark or one jump, and a minimum over a short time near a
typical time is near the value. Files: P1645Defs, P1674 (`fit_all`), P2110Order, P1867 (`fair_ae`). Named steps: S48.TreeExists, S48.FanTheorem. -/
def Gap6 : Prop := OnMarks fun x h p => ∃ δ > 0, ∀ C : ℕ → Bool → ℝ, (∀ i e, |C i e - cutsOf (mosaicRequests h) p.2 i e| ≤ δ) → ∀ (f f' : Spot) (b : S12.Address) (l : Loc) (V V' W W' : ℝ),
  LReads (surfaceInput x p.1) (mosaicRequests h) p.2 (cutsOf (mosaicRequests h) p.2) f b l V → LReads (surfaceInput x p.1) (mosaicRequests h) p.2 (cutsOf (mosaicRequests h) p.2) f' b l V' →
  LReads (surfaceInput x p.1) (mosaicRequests h) p.2 C f b l W → LReads (surfaceInput x p.1) (mosaicRequests h) p.2 C f' b l W' → V < V' → W < W'

/-- What is used of the tree of one surface with an exploration. -/
structure Ready (v : SurfaceInput) (D : K13.Data) (V : S12.Address → K13.Visit) : Prop where
  facts : P2036.TreeFacts v
  fine : TreeFine v
  toured : Toured v D V
  apart : Apart v D V
  land : Land v D V
  sides : Sides v

/-- THE PLACES OF x ARE THE PLACES OF y (`Twinned`), deterministic. Induct over the address b (a mother has a smaller number than her child). `ring`: `P2067.ring_tours`, `enters_kid`, `track_only`, as in `rings_match`, for all positive children of b (also with
numbers above m); g is continuous, as both rings are run through once. Rims: the root, the red root and a positive child from g; a bridged child from the side of its mother just before the jump. `source`, `aim`, landings: the same point of the sphere by `SameRoute.trunk`,
`rest` and `Only`, so the same ring and fraction by `Apart`. Sides at the start: `fall`, with the order against the target and the source. Birth on a side: `ring`. KEY, a place survives from its birth t₀ to t in x iff in y: if not in y, take a place H₁ a little above which still
survives in x (`arcs`); by `dips` there is a landing below H₁ in y; by `Land` it is a place of y, already present at t₀, so its partner is a place of x at t₀ below H₁, and it is the landing of x at the partner jump: a contradiction. Order at one cut: places of different
births lie in the order of their births, the old ones lowest; places of one ring in the order of the fractions; old ones in the order of the rim. The place determines its height. Files: P2114Defs, P2067Tree, P2067Rim, P2067Sets, P1991Frame. No named step. -/
def Gap7 : Prop := ∀ (v v' : SurfaceInput) (D D' : K13.Data) (V V' : S12.Address → K13.Visit) (z a : ℂ) (ha : a ≠ 0) (m : ℕ) (φ : S12.Address → S12.Address) (θ : S12.Address → ℝ≥0 ≃o ℝ≥0),
  Ready v D V → Ready v' D' V' → Function.Injective v.2.1.1.1.2 → affineSphere z a D'.2 = D.2 → Partners m (reframe z a v) v' φ θ → 0 < m →
  ∃ g, Twinned v v' (fun d c => (P1991.move z a ha).symm (ringPath v D V d c)) (ringPath v' D' V') m φ θ g

/-- MARKED PLACES ARE CUTS AMONG THE PLACES, deterministic. If the cuts of y are cuts of x (`CutPair`), a marked place of y is one of x, and two of them have the same order. First: the places `Here` are dense on every rim and side (from `Sides.arcs`, induct over the
address). Then, by induction over `LReads` of y, a marked place W of y is a marked place V of x, and no partners (H,H') lie on different sides of V and W: `root`, `full`, `source`, `target` from `Twinned`; `low`: the places below it at the cut c₃ are those which are there at
c₁ and at c₂, on both surfaces; `slice`, `inside`, `blue`, `red`: a point of a ring, or one of its ends; `fall`: the order against the target; `stay`: a place below V survives; `born`: the side of the mother just before the jump. Two places V < V' of x have two points
`Here` between them, whose partners separate W and W'. Partners of addresses: `P2067.kid_inj`, `Partners.kids`, `name_unique`. Files: P2114Defs, P2114Cuts, P2067Names, P2067Codes. No named step. -/
def Gap8 : Prop := ∀ (v v' : SurfaceInput) (γ γ' : S12.Address → ℝ → ST1.Sphere) (z a : ℂ) (m : ℕ) (φ : S12.Address → S12.Address) (θ : S12.Address → ℝ≥0 ≃o ℝ≥0) (g : S12.Address → ℝ → ℝ)
  (q : MosaicRequests) (u : MosaicMarks) (C : ℕ → Bool → ℝ) (q' : MosaicRequests) (u' : MosaicMarks) (C' : ℕ → Bool → ℝ),
  TreeFine v → TreeFine v' → Sides v → Sides v' →
  Partners m (reframe z a v) v' φ θ → Twinned v v' γ γ' m φ θ g → CutPair v v' q u C q' u' C' m φ θ g →
  ∀ (b : S12.Address) (l : Loc) (f f' : Spot) (W W' : ℝ), Encodable.encode b < m → LReads v' q' u' C' f (φ b) l W → LReads v' q' u' C' f' (φ b) l W' →
    ∃ V V', LReads v q u C f b l V ∧ LReads v q u C f' b l V' ∧ (V < V' → W < W') ∧ (V' < V → W' < W)

/-! ### Assembly -/

section
variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']

/-- Partners of partners: a ring with a number below m, and its partner. -/
theorem pair_whole {v v' : SurfaceInput} {z a : ℂ} {m : ℕ} {φ : S12.Address → S12.Address} {θ : S12.Address → ℝ≥0 ≃o ℝ≥0} (P : Partners m (reframe z a v) v' φ θ) {d : S12.Address} (hd : Encodable.encode d < m)
    (hw : Whole' v m d) : RingPair v v' m φ θ d (φ d) := by
  rcases hw with rfl | ⟨b,n,k,τ,c,rfl,hb,h1,h2,h3⟩
  · exact .inl ⟨rfl,P.blue⟩
  have hk : ix (if k = 0 then F14.Side.left else .right) = k := by fin_cases k <;> rfl
  obtain ⟨n',e,hn⟩ := P.kids b n hb hd
  obtain ⟨p,p',g1,g2,g3,-⟩ := (P.route _ hd).nodes
  cases Option.some.inj (h2.symm.trans g1)
  refine .inr ⟨b,n,n',if k = 0 then .left else .right,τ,_,_,hb,rfl,e,⟨by rw [hk]; exact h1,c,h2,h3,rfl⟩,⟨by rw [hk]; exact hn k τ h1,p',by rw [← e]; exact g2,(congrArg Prod.fst g3).trans h3,rfl⟩⟩

/-- An admissible chart has requests. -/
theorem requests_ne {x : PalmSample} (hn' : Nonempty (ST1.FlagSphere (ST1.representative x.2.1.1.1).1.val)) {P : ℝ} {h : ℕ} {m : MosaicMarks} (H : finiteMosaicAdmissible x P h m) : 0 < (mosaicRequests h).length := by
  by_contra hn
  have h0 : mosaicRequests h = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.1 (not_lt.1 hn))
  have h1 : finiteMosaicPieces x P h m = [] := by simp [finiteMosaicPieces, h0]
  have h2 := H.2.2.2.1
  rw [h1] at h2
  simp only [List.not_mem_nil, iUnion_of_empty, iUnion_empty] at h2
  obtain ⟨z⟩ := hn'
  exact (h2 ▸ mem_univ z : z ∈ (∅ : Set _))

/-- The address of the caller (i,n) does not depend on the stage. -/
theorem addr_const (x : RawSurfaceData Ω) (h : ℕ) (p : Ω × MosaicMarks) (i n j : ℕ) : (stages x h p j).addr i n = (stages x h p 0).addr i n := rfl

/-- **One pair of samples**: the order at the late stages, from the strict order of the limits and `Rigid`. -/
theorem order_of {x : RawSurfaceData Ω} {y : RawSurfaceData Ω'} {h h' : ℕ} {p : Ω × MosaicMarks} {p' : Ω' × MosaicMarks} (hx : Tendsto x.primary.scale atTop atTop) (hy : Tendsto y.primary.scale atTop atTop)
    {i n : ℕ} {f f' : Spot} {l : Loc} (hR : Rigid (stages x h p) (stages y h' p')) {V V' W W' : ℝ}
    (x1 : ∀ ε > 0, ∀ᶠ j in atTop, ∀ v : ℤ, Reads (stages x h p j) f ((stages x h p j).addr i n) l v → |(v : ℝ) / x.primary.scale j - V| ≤ ε)
    (x2 : ∀ ε > 0, ∀ᶠ j in atTop, ∀ v : ℤ, Reads (stages x h p j) f' ((stages x h p j).addr i n) l v → |(v : ℝ) / x.primary.scale j - V'| ≤ ε)
    (y1 : ∀ ε > 0, ∀ᶠ j in atTop, ∀ v : ℤ, Reads (stages y h' p' j) f ((stages y h' p' j).addr i n) l v → |(v : ℝ) / y.primary.scale j - W| ≤ ε)
    (y2 : ∀ ε > 0, ∀ᶠ j in atTop, ∀ v : ℤ, Reads (stages y h' p' j) f' ((stages y h' p' j).addr i n) l v → |(v : ℝ) / y.primary.scale j - W'| ≤ ε)
    (lt : V < V' → W < W') (gt : V' < V → W' < W)
    (eq : V = V' → ∃ B : ℕ, ∀ᶠ j in atTop, ∀ v v' : ℤ, Reads (stages x h p j) f ((stages x h p j).addr i n) l v → Reads (stages x h p j) f' ((stages x h p j).addr i n) l v' → |v - v'| ≤ B) :
    ∀ᶠ j in atTop, ∀ v v' w w' : ℤ, Reads (stages x h p j) f ((stages x h p j).addr i n) l v → Reads (stages x h p j) f' ((stages x h p j).addr i n) l v' → Reads (stages y h' p' j) f ((stages y h' p' j).addr i n) l w →
      Reads (stages y h' p' j) f' ((stages y h' p' j).addr i n) l w' → (v ≤ v' ↔ w ≤ w') := by
  have strict : ∀ {P : ℝ} {A B : ℝ} {a b : ℤ}, 0 < P → A < B → |(a : ℝ) / P - A| ≤ (B - A) / 3 → |(b : ℝ) / P - B| ≤ (B - A) / 3 → a < b := fun {P A B a b} hP hAB h1 h2 => by
    have e1 := (abs_le.1 h1).2
    have e2 := (abs_le.1 h2).1
    have : (a : ℝ) / P < b / P := by linarith
    exact_mod_cast (div_lt_div_iff_of_pos_right hP).1 this
  rcases lt_trichotomy V V' with h0 | h0 | h0
  · have k := lt h0
    filter_upwards [x1 _ (by linarith : (0:ℝ) < (V' - V) / 3),x2 _ (by linarith : (0:ℝ) < (V' - V) / 3),y1 _ (by linarith : (0:ℝ) < (W' - W) / 3),y2 _ (by linarith : (0:ℝ) < (W' - W) / 3),
      hx.eventually_gt_atTop 0,hy.eventually_gt_atTop 0] with j a1 a2 a3 a4 a5 a6 v v' w w' r1 r2 r3 r4
    exact iff_of_true (strict a5 h0 (a1 v r1) (a2 v' r2)).le (strict a6 k (a3 w r3) (a4 w' r4)).le
  · obtain ⟨B,hB⟩ := eq h0
    filter_upwards [hB,hR B i n i n f f' f f l l 1 (.inl rfl) (.inl rfl)] with j b1 b2 v v' w w' r1 r2 r3 r4
    have := b2 .refl v v' v v w w' w w r1 r2 r1 r1 r3 r4 r3 r3 (.inl (by simpa using b1 v v' r1 r2))
    simp only [one_mul, sub_self, add_zero] at this
    omega
  · have k := gt h0
    filter_upwards [x1 _ (by linarith : (0:ℝ) < (V - V') / 3),x2 _ (by linarith : (0:ℝ) < (V - V') / 3),y1 _ (by linarith : (0:ℝ) < (W - W') / 3),y2 _ (by linarith : (0:ℝ) < (W - W') / 3),
      hx.eventually_gt_atTop 0,hy.eventually_gt_atTop 0] with j a1 a2 a3 a4 a5 a6 v v' w w' r1 r2 r3 r4
    exact iff_of_false (not_le.2 (strict a5 h0 (a2 v' r2) (a1 v r1))) (not_le.2 (strict a6 k (a4 w' r4) (a3 w r3)))
end

/-- **THE PLAN.** -/
theorem Gap5_plan (hi : CriticalFK.I01.FieldInputMeasurable) (hT : CriticalFK.S48.TreeExists) (hF : CriticalFK.S48.FanTheorem) (hC : CriticalFK.S02.T1_1) (h9 : CriticalFK.S08.P5_9)
    (g1 : CriticalFK.P2114.Gap1) (g2 : CriticalFK.P2114.Gap2) (g3 : CriticalFK.P2114.Gap3) (g4 : CriticalFK.P2114.Gap4) (g5 : CriticalFK.P2114.Gap5) (g6 : CriticalFK.P2114.Gap6) (g7 : CriticalFK.P2114.Gap7)
    (g8 : CriticalFK.P2114.Gap8) : CriticalFK.P2069.Gap5 := by
  intro κ κ' Ω Ω' _ _ _ _ x y T T' F F' L N t hx hy ex ey hv ht hr z a Z ha U W hW K hK hKW e G hG hg ρ hρ hZ m Γ hΓ hl
  have hN := ae_all_iff.2 fun h' : ℕ => g4 κ' Ω' y hy.1 ey h'
  obtain ⟨N₀,s0,m0,n0⟩ := exists_measurable_superset_of_null (ae_iff.1 hN)
  refine ⟨N₀,m0,n0,?_⟩
  have mx := Measure.ae_ae_of_ae_prod ((g4 κ Ω x hx.1 ex e.1.key.requests).and ((g5 κ Ω x hx.1 ex e.1.key.requests).and (g6 κ Ω x hx.1 ex e.1.key.requests)))
  have fx := hΓ.fst_ae (sample_ae hi hx.1 ((P2036.facts_sample hT hF hx.1).and ((live_ae hT hF hx.1).and ((P703.surface_marks hx.1).and ((P2135.Gap1_of hT hF κ Ω x hx.1 ex e.1 m).and
    ((P2136.Gap2_of hT hF κ Ω x hx.1 ex).and ((P2137.Gap3_of hT hF κ Ω x hx.1 ex).and ((P1860.fit_ae hT hF hx.1).and ((P2080.Gap3_of hT hF hC h9 κ Ω x hx.1).and
      ((g1 κ Ω x hx.1 ex).and ((g2 κ Ω x hx.1 ex).and ((g3 κ Ω x hx.1 ex).and mx))))))))))))
  have fy := hΓ.snd_ae (sample_ae hi hy.1 ((P2036.facts_sample hT hF hy.1).and ((live_ae hT hF hy.1).and ((P2136.Gap2_of hT hF κ' Ω' y hy.1 ey).and ((P2137.Gap3_of hT hF κ' Ω' y hy.1 ey).and ((P1860.fit_ae hT hF hy.1).and
    ((P2080.Gap3_of hT hF hC h9 κ' Ω' y hy.1).and ((P2078.Gap1_of hT hF κ' Ω' y hy.1).and ((busy_ae hT hF (P1621.kind_of_surface hy.1)).and ((P2103.Gap1_of hT hF hC h9 κ' Ω' y hy.1).and
      ((g1 κ' Ω' y hy.1 ey).and ((g2 κ' Ω' y hy.1 ey).and (g3 κ' Ω' y hy.1 ey)))))))))))))
  filter_upwards [fx,fy,hl] with r ⟨x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12⟩ ⟨y1,y2,y3,y4,y5,y6,y7,y8,y9,y10,y11,y12⟩ hr
  filter_upwards [x4,P1867.fair_ae,x12] with u hu hfair ⟨u1,u2,u3⟩ hGu hB h' l' w₀ X
  obtain ⟨bound,hb⟩ := (hg _ hGu).1.2.1
  have hbd : ∀ᶠ j in atTop, (r.1.1,u) ∈ finiteChartEvent x.primary e.1 bound j := hb
  have admx : eventuallyAdmissible x.primary r.1.1 e.1.key.requests u := hbd.mono fun j hj => hj.2.1
  replace u1 := u1 admx
  replace u2 := u2 admx
  obtain ⟨δ,hδ,u3⟩ := u3 admx
  replace hu := hu (hg _ hGu).1.2.1 hB
  obtain ⟨D,D',R,R',N1,N2,hroot⟩ := hr.start
  obtain ⟨V,TV⟩ := toured R N1
  obtain ⟨V',TV'⟩ := toured R' N2
  change Toured (surfaceInput x r.1.1) D V at TV
  change Toured (surfaceInput y r.2.1) D' V' at TV'
  obtain ⟨φ,θ,s1,s2,s3,s4⟩ := hr.link.skeleton
  have P : Partners m (reframe z a (surfaceInput x r.1.1)) (surfaceInput y r.2.1) φ θ := ⟨s1,s2,s3,s4⟩
  obtain ⟨j₀,hj₀⟩ := hbd.exists
  have hchart : ∀ k lo hi, Band (mosaicRequests e.1.key.requests) k lo hi → lo < hi := fun k lo hi h => chart_bands hj₀.2.1 h
  have hinj : Function.Injective (surfaceInput x r.1.1).2.1.1.1.2 := x3
  have fine := tree_fine x1 TV x2
  have fine' := tree_fine y1 TV' y2
  have E : Env x y z a e.1.key.requests r.1.1 u r.2.1 h' l' w₀ m φ θ :=
    ⟨ha,hinj,x7.1,y5.1,fine,fine',P,hB,X.form,hj₀.1.1,X.shape,X.bands,X.pieces,X.jumps,X.callers,⟨x5.1,x5.2⟩,⟨y3.1,y3.2⟩,hu,y6,y7,y8,y9,
      fun k k' lo hi lo' hi' h _ e => fair_apart hfair (hchart _ _ _ h) e⟩
  -- an admissible chart has a request, whose caller has a number below m
  have hm : 0 < m := by
    have h0 := List.getElem?_eq_getElem (requests_ne ⟨(x.primary.placement r.1.1 j₀).symm (OnePoint.infty : OnePoint ℂ)⟩ hj₀.2.1)
    obtain ⟨r₀',h0'⟩ := E.partner h0
    obtain ⟨b,h1,-⟩ := E.caller h0 h0' (Nat.zero_le _)
    exact (Nat.zero_le _).trans_lt h1
  obtain ⟨g,TW⟩ := g7 _ _ D D' V V' z a ha m φ θ ⟨x1,fine,TV,x9 D V TV,x10 D V TV,x11⟩ ⟨y1,fine',TV',y10 D' V' TV',y11 D' V' TV',y12⟩ hinj hroot P hm
  have match_ : ∀ d, Encodable.encode d < m → Whole' (surfaceInput x r.1.1) m d → _ := fun d h1 h2 => TW.ring d (φ d) (pair_whole P h1 h2)
  have Q : Rims x y z a e.1.key.requests r.1.1 u r.2.1 m φ (ringPath (surfaceInput x r.1.1) D V) (ringPath (surfaceInput y r.2.1) D' V') g := by
    refine ⟨fun d h1 h2 => ⟨(match_ d h1 h2).1.zero,(match_ d h1 h2).1.one,(match_ d h1 h2).1.mono⟩,fun d h1 h2 c hc c' hc' hcc => ?_,fun d hd => rim_once y1 TV' hd,x6 D V TV _ u,y4 D' V' TV'⟩
    rw [(match_ d h1 h2).1.arcs c hc c' hc' hcc, ← P1991.move_coe ha]
    ext p
    simp only [mem_image, mem_preimage]
    exact exists_congr fun s => and_congr_right fun _ => (P1991.move z a ha).toEquiv.symm_apply_eq
  -- different addresses have different partners
  have inj : Inj m φ := fun b d hb hd hbd => by
    have e1 := E.left0 hb
    have e2 := E.left0 hd
    rw [hbd] at e1
    refine rest_zero x7.1 x8 fine ?_
    have := e1.symm.trans e2
    rw [← P1991.move_coe ha] at this
    exact (P1991.move z a ha).surjective.preimage_injective this
  obtain ⟨V₀,hV,hV'⟩ := (cuts_near E Q (fun d h1 h2 => (match_ d h1 h2).2) inj (blockMarks e) hδ).exists_mem
  refine ⟨V₀,hV,fun w hw hwN ⟨_,_,adm,rig⟩ => ?_⟩
  obtain ⟨C,c1,c2⟩ := hV' w hw
  have yy : ∀ h₁ : ℕ, eventuallyAdmissible y.primary r.2.1 h₁ (mix (blockMarks e) w₀ w,l') → LimitsAt y h₁ (mixed e r.2.1 l' w₀ w) := by
    by_contra hh
    exact hwN (s0 hh)
  have yh := yy h' adm
  have hne : 0 < (mosaicRequests h').length := by
    obtain ⟨j,hj⟩ := (show ∀ᶠ j in atTop, finiteMosaicAdmissible (y.primary.finite j r.2.1) (y.primary.scale j) h' (mix (blockMarks e) w₀ w,l') from adm).exists
    exact requests_ne ⟨(y.primary.placement r.2.1 j).symm (OnePoint.infty : OnePoint ℂ)⟩ hj
  have hne' : 0 < (mosaicRequests e.1.key.requests).length := by rwa [← E.form.length]
  -- the caller (i,n) of y is the partner of the caller (i,n) of x
  have names : ∀ i n, ∃ b, Encodable.encode b < m ∧ TreeName (surfaceInput x r.1.1) ((stages x e.1.key.requests (r.1.1,u) 0).addr i n) b ∧
      TreeName (surfaceInput y r.2.1) ((stages y h' (mixed e r.2.1 l' w₀ w) 0).addr i n) (φ b) := fun i n => by
    cases hri : (mosaicRequests e.1.key.requests)[i]? with
    | none =>
      have hri' : (mosaicRequests h')[i]? = none := by
        rw [List.getElem?_eq_none_iff] at hri ⊢
        rwa [E.form.length]
      have a1 : (stages x e.1.key.requests (r.1.1,u) 0).addr i n = [] := by unfold Stage.addr Stage.req; show ((mosaicRequests e.1.key.requests)[i]?.map _).getD [] = []; rw [hri]; rfl
      have a2 : (stages y h' (mixed e r.2.1 l' w₀ w) 0).addr i n = [] := by unfold Stage.addr Stage.req; show ((mosaicRequests h')[i]?.map _).getD [] = []; rw [hri']; rfl
      have h0 := List.getElem?_eq_getElem hne'
      obtain ⟨r₀',h0'⟩ := E.partner h0
      obtain ⟨b,h1,h2,-⟩ := E.caller h0 h0' (Nat.zero_le _)
      rw [List.take_zero] at h2
      obtain rfl : b = [] := h2
      exact ⟨[],h1,by rw [a1]; exact (rfl : ([] : S12.Address) = []),by rw [a2]; exact s1⟩
    | some q =>
      obtain ⟨q',hq'⟩ := E.partner hri
      have hlen := (E.form.form i q q' hri hq').2.2
      rw [addr_eq (S := stages x e.1.key.requests (r.1.1,u) 0) hri,addr_eq (S := stages y h' (mixed e r.2.1 l' w₀ w) 0) hq']
      obtain ⟨b,h1,h2,-,h3,-⟩ := E.caller hri hq' (min_le_right n q.address.length)
      refine ⟨b,h1,?_,?_⟩
      · rcases le_total n q.address.length with hn | hn
        · rwa [min_eq_left hn] at h2
        · rw [min_eq_right hn, List.take_length] at h2; rwa [List.take_of_length_le hn]
      · rcases le_total n q.address.length with hn | hn
        · rwa [min_eq_left hn] at h3
        · rw [min_eq_right hn, ← hlen, List.take_length] at h3; rwa [List.take_of_length_le (hlen ▸ hn)]
  intro i n f f' l
  by_contra hno
  have often := not_eventually.1 hno
  simp only [not_forall] at often
  obtain ⟨b,hbm,b1,b2⟩ := names i n
  obtain ⟨b₁,V₁,d1,d2,d3⟩ := u1 i n f l (often.mono fun j ⟨v,_,_,_,h,_⟩ => ⟨v,h⟩)
  obtain ⟨b₂,V₂,e1,e2,e3⟩ := u1 i n f' l (often.mono fun j ⟨_,v,_,_,_,h,_⟩ => ⟨v,h⟩)
  obtain ⟨b₃,W₁,f1,f2,f3⟩ := yh i n f l (often.mono fun j ⟨_,_,v,_,_,_,h,_⟩ => ⟨v,h⟩)
  obtain ⟨b₄,W₂,k1,k2,k3⟩ := yh i n f' l (often.mono fun j ⟨_,_,_,v,_,_,_,h,_⟩ => ⟨v,h⟩)
  obtain rfl := name_unique fine _ b1 d1
  obtain rfl := name_unique fine _ b1 e1
  obtain rfl := name_unique fine' _ b2 f1
  obtain rfl := name_unique fine' _ b2 k1
  obtain ⟨V₃,V₄,j1,j2,j3,j4⟩ := g8 _ _ _ _ z a m φ θ g _ u C _ _ _ fine fine' x11 y12 P TW c2 b l f f' W₁ W₂ hbm f2 k2
  exact hno (order_of x7.1.sam.fine.base.scale y5.1.sam.fine.base.scale rig d3 e3 f3 k3 (fun h => j3 (u3 C c1 f f' b l _ _ _ _ d2 e2 j1 j2 h)) (fun h => j4 (u3 C c1 f' f b l _ _ _ _ e2 d2 j2 j1 h))
    fun h => u2 i n f f' l b V₁ b1 d2 (h ▸ e2))

end CriticalFK.P2114
#print axioms CriticalFK.P2114.Gap5_plan
