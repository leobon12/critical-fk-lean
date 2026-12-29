import CriticalFK.P1899Assembly
import CriticalFK.P1622Plan
import CriticalFK.P2067Normal
import CriticalFK.P1621Plan
import CriticalFK.P1627
import CriticalFK.P705Plan
import CriticalFK.P1868Tidy
import CriticalFK.P873Outline

/-! PLAN for `P1899.StandardSlices`: seven open pieces, which do not use each other, and the assembly. READ FIRST `P1899Rel` (the notions).
Order of the argument: fields of shell and prototype (`P1627.Gap8_of`, proved); one signed field and one central loop (1); one set of ends (2); then the trees agree: the first m
addresses (3), everything inside the disk of radius 3 (4); a good chart of x (`P2067.ChartsNormal`) serves y too (5), with the same refined places (6) and names (7).
Assembly (proved): `linked_family`, `P1899Assembly.assemble`, `StandardSlices_plan`. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1899
open CriticalFK.S15 CriticalFK.I01 CriticalFK.P557 CriticalFK.P701 CriticalFK.S11
open CriticalFK.P1602 hiding Full SliceAlike SharedSlices PooledShells
open K13 (Data IsExploration)
open P1868 (Full IsTidy)
open P598 (Good)

/-- Topic: law of the fields, law of the explored inputs, shell, label. -/
abbrev RawTopic := Measure Fields → Measure Full → GridCode → ℕ → Prop

/-- Φ holds for the law Λ of explored inputs of every surface of random size with a tidy exploration, for every free shell c with label i. -/
def ForShellLaws (Φ : RawTopic) : Prop :=
  ∀ (Ω₀ : Type) [MeasurableSpace Ω₀] (x₀ : RawSurfaceData Ω₀), IsSurface .free x₀ → ∀ q, IsExploration q (I01.inputLaw x₀) → IsTidy q (I01.inputLaw x₀) →
    ∀ (c : GridCode) (i : ℕ), Free c → (ringAt c).label = i → Φ (fieldsLaw x₀) (K13.jointInput x₀ q) c i

/-- Balls about S miss the open disk of radius 4 about 10. -/
def Off (S : Finset ℂ) (ρ : ℝ) : Prop := 0 < ρ ∧ ∀ s ∈ S, Disjoint (Metric.closedBall s ρ) (points (disk 4))

/-- One signed field and one central loop. Over every coupling P of the fields of shell and prototype there is a coupling of explored inputs with `BaseAlike`: same loops, J' the same after the similarity, the
central loop is the image, blue goes to blue, the third mark stays red. Nothing is said about sources, targets and ρ. Idea: the loops are read from the added field J, so they are the same.
Given both fields, central loop and blue side have the class of the counting of the loops with a fair side (`pairContinuumClass`, `K13.surface_class`, `P1604Law`): every loop and every side has a positive chance on both
sides, so take the image. J is painted with the colour of the first mark (`I01.paintSample`), so the side agrees with J. J' given the marked sphere is drawn like J (`IsExploration.field`), and its base level is fixed by the
colours; the companion kernel is invariant under similarities (`S43.WholePlaneMobius`). ∞ is fixed, therefore `onRed`. The rest (tree, places, charts, ends) from the conditional law given these readings (`P1622.lift`,
`P1622Lift`). Files: P1899Rel, P1622Lift, K13Defs, K13OneLaw, P1604Law, P1602Frame, P705Parity. -/
def Gap1 : Prop := ForShellLaws fun Fl Λ c i => ∀ (S : Finset ℂ) (ρ : ℝ), Off S ρ → ∀ P : Measure (Fields × Fields), IsProbabilityMeasure P →
  P.map Prod.fst ≪ Fl → Fl ≪ P.map Prod.fst → P.map Prod.snd ≪ Fl → (∀ᵐ p ∂P, BallChange S ρ (shellShift c) (size c) (ratio i) p.1 p.2) →
    ∃ Γ, Pairs Λ (BaseAlike c i S ρ) Γ

/-- One set of ends. A coupling with `BaseAlike` can be changed to one with `ExploredAlike`: keep marked spheres, fields and charts, draw the ends again. Idea: given the base the ends of all callers and ρ are independent
(`IsExploration.fresh`, `freshLaw`), uniform by length. Off the balls the length of the prototype is that of the shell times one constant (`S14.BoundaryRemeasure`, P320), and the two charts of a caller differ by a Moebius
map. So a caller whose rim misses the balls has the same law of ends: take the same ends. Only finitely many callers meet both the ring and a ball (loops of a given size are locally finite): for these the
source is in the ring in both or in none, and the targets in the ring are the same in their order (independent uniform points: the subsequence in the ring is again independent uniform). All others are free.
Callers of kind 1: all ends are the pole (`P1868.source_half`, `localTarget_half`). ρ like a source. Files: P1899Rel, P1868Use, P1622Lift, P1853Ends, P1853Seen, P320, S11DefsExperiment. -/
def Gap2 : Prop := ForShellLaws fun _ Λ c i => ∀ (S : Finset ℂ) (ρ : ℝ), Off S ρ → ∀ Γ, Pairs Λ (BaseAlike c i S ρ) Γ → ∃ Γ', Pairs Λ (ExploredAlike c i S ρ) Γ'

/-- The first m addresses. For almost every r and all small balls the first m addresses of the two trees show the same nodes up to the area, and all their children have the same cells and rims. Idea: the points of S lie on no
loop and on no branch, so small balls miss the rims and the branches of the visits of the first m addresses, and each ball lies inside one child of each of them. So these callers have all their ends in common
(`ExploredAlike.far`), the branch to the same goal is the same curve (`P1864.branch_similar`), side lengths have the factor 2^i and the clock too (`S14.WeightedJumpClock`, `S14.PositiveJumpClock`, P320), hence the jumps have
the same order and the children the same numbers: induction over addresses with `K13.IsTour` (`Child`, `Cut`, `Names`). Only the area sees the balls. B n is a Borel function of r up to null sets (as in
`K13.determines_countable`); G: `P1868.joint_ae`. Files: P1899Rel, P1868Use, K13Defs, K13Unique, P1853Tour, P1853Node, P1864, P1863Size. -/
def Gap3 : Prop := ForShellLaws fun _ Λ c i => ∀ (S : Finset ℂ) (ρ : ℕ → ℝ), (∀ n, Off S (ρ n)) → Tendsto ρ atTop (𝓝 0) → ∀ m, Forces Λ c i S ρ (FirstAlike c i m)

/-- Inside the disk of radius 3. For almost every r and all small balls: below an address whose cell lies in the image of this disk both trees are the same, with areas. Idea: an address with a cell in the disk has
finitely many ancestors which leave the disk of radius 7/2 (loops of a given size are locally finite), and small balls miss their rims and branches, so the address has the same visit in both trees (as in Gap3; prove
here what is needed for finitely many addresses). Below it all callers lie in the disk of radius 4, where the real fields agree up to the similarity and the constant i log 2, so all ends are the same
(`ExploredAlike.far`), lengths have the factor 2^i and areas 4^i (S04.L4_5, P320): induction over addresses with `K13.IsTour`. The finitely many ancestors depend on r alone: this gives B n.
Files: P1899Rel, P1868Use, K13Defs, K13Unique, P1853Tour, P1853Pair, P1864, P1863Size. Named steps: S04.L4_5 (never S11.C6_15). -/
def Gap4 : Prop := ForShellLaws fun _ Λ c i => ∀ (S : Finset ℂ) (ρ : ℕ → ℝ), (∀ n, Off S (ρ n)) → Tendsto ρ atTop (𝓝 0) → Forces Λ c i S ρ (InnerAlike c i)

/-- Every request of the chart c follows one of the first m addresses of the tree. -/
def Below {Ω : Type} [MeasurableSpace Ω] (m : ℕ) (x : RawSurfaceData Ω) (c : FiniteChartCode) (z : Ω × MosaicMarks) : Prop :=
  ∀ r ∈ mosaicRequests c.key.requests, ∃ a : S12.Address, Encodable.encode a < m ∧ P873.Follows x.primary z.1 r.address a

/-- `ChartsHave` for charts below the number m of the link. -/
def ChartsBelow (S : ∀ {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'], GridCode → RawSurfaceData Ω → RawSurfaceData Ω' → BlockLimits Ω → BlockLimits Ω' →
    LocalChartType → (Ω × MosaicMarks) × (Ω' × MosaicMarks) → Prop) : Prop :=
  ForShells fun c i _ _ _ _ x y L N => ∀ (m : ℕ) Λ, P1622.Couples (ptLaw x) (ptLaw y) Λ → (∀ᵐ q ∂Λ, Linked c i m (ptInput x q.1) (ptInput y q.2)) →
    ∀ᵐ q ∂Λ, ∀ e, OneChart c x y e (ptChart q.1,ptChart q.2) → Below m x e.1 (ptChart q.1) → S c x y L N e (ptChart q.1,ptChart q.2)

/-- One chart for both. A good chart e of x uses finitely many addresses and labels, say below m. Over inputs which are linked up to m there is ONE code e' which is good for x and for y, with marks which have a density, and
with the same whole pieces of all blocks. Idea: addresses select children by cutoffs in units of the central perimeter, and all lengths have one factor: same children. Cutoffs of jumps and bands of times count in the unit P,
and that of y is 2^i times smaller: a jump above the cutoff in x is above it in y, its rank belongs to the marks; for the times replace the bands of e by bands which contain the old ones and their
images under the change of the clock (`P887.moveCode`, `GoodBands`, `moveMarks`: rows and local type do not change). So e' is a moved e, one of countably many: cut Γ into countably many parts. The marks of y are those of
x moved by the change of the clock: a density. Stability for y: `P551.ChartCodeStabilizes_of`. Covering: whole pieces are the same (`FirstAlike` for the cells of all blocks: a ball lies inside a child).
Files: P1899Rel, P887Moves, P551, P591Cut, P598Reading, I01DefsMosaicRequests. Named steps: I01.ChartsFromInput, I01.L7_11. For empty G take E = ∅, Λ = 0.
New at the end: e' is below m, i.e. its requests follow the first m addresses; choose E m that way. -/
def Gap5 : Prop := ForShells fun c i _ _ _ _ x y _ _ =>
  ∀ (e : LocalChartType) (G : Set (_ × MosaicMarks)), (G.Nonempty → P1629.Normal e.1) → MeasurableSet G → (∀ p ∈ G, Good .marks x (shellBandOf c) (points (shellInner c)) e p) →
    ∃ E : ℕ → Set (_ × MosaicMarks), (∀ m, MeasurableSet (E m) ∧ E m ⊆ G) ∧ (∀ᵐ p ∂x.primary.law.prod mosaicMarkLaw, p ∈ G → ∃ m, p ∈ E m) ∧
      ∀ m Γ, P1622.Couples (surfaceLaw .marks x) (surfaceLaw .marks y) Γ → (∀ᵐ r ∂Γ, Linked c i m (fieldInput x r.1) (fieldInput y r.2)) →
        ∃ Λ, P1622.Couples (ptLaw x) (ptLaw y) Λ ∧ Λ.map P1622.samples ≪ Γ ∧
          Γ.restrict {r | mosaicMarkLaw {u | (r.1.1,u) ∈ E m} ≠ 0} ≪ Λ.map P1622.samples ∧
          ∀ᵐ q ∂Λ, ∃ e', P1629.Normal e'.1 ∧ OneChart c x y e' (ptChart q.1,ptChart q.2) ∧ Below m x e'.1 (ptChart q.1)

/-- Refined places of a common chart. All refined pieces of its block are the same sets after the similarity, and lie in the closure of `innerWindow`. Idea: whole piece k is a passage, a part of a ring or a remaining cell. The
passage of y with this set is the image of the passage of x (a simple curve, not run backwards: `S07.P5_3`), and inside the ring the clock has one factor, so equal fractions give equal parts; the same for the length on a ring;
entries are children cut off in the ring or terminals there, and by `InnerAlike` the trees below them have the same cells. Limits of finite pieces are those of the trees as in P591Cut. A part lies in the closed whole piece,
and that lies in the window (`PlacesInside`). Compare `P1622.Gap7`. Files: P1899Rel, P591Cut, P1624Defs, I01DefsActualSurface (`refinedCell`). Named steps: I01.ChartsFromInput, S07.P5_3. -/
def Gap6 : Prop := ChartsBelow fun c x y _ _ e q =>
  ∀ r, pieceSet y e.1 e.2 q.2 r = affineSphere (shellShift c) (size c) ⁻¹' pieceSet x e.1 e.2 q.1 r ∧ pieceSet y e.1 e.2 q.2 r ⊆ pt '' closure (points innerWindow)

/-- Names of a common chart. The entries of its block have the same modes in x and in y, and the trees below them the same signs, sources and labels. Idea: entry i of x and entry i of y are the same child or terminal, with a
cell in the ring, so by `InnerAlike` the nodes below are the same up to the unit; `entryData` numbers the labels inside the entry, and `nodeNames` forgets lengths, areas and times. The order of the entries is by size, and all
sizes have one factor. Compare `P1622.Gap8`. Files: P1899Rel, P591Cut, P560Subtrees, I01DefsBlockSamples (`entryData`). Named steps: I01.ChartsFromInput, S08.P5_11. -/
def Gap7 : Prop := ChartsBelow fun _ _ _ L N e q => SameNames L N e.1 e.2 q

/-! ### Windows -/

theorem disk_off {c : GridCode} (hc : Free c) : FreeDisk (shellShift c) (size c) 10 4 := by
  have hr := radius_pos c
  refine ⟨⟨isCompact_closedBall _ _,?_,?_⟩,?_⟩
  · rw [Metric.mem_closedBall, dist_eq_norm]; norm_num
  · rw [Metric.mem_closedBall, dist_eq_norm]
    have : ‖(1:ℂ) - 10‖ = 9 := by rw [show (1:ℂ) - 10 = ((-9 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real]; norm_num
    rw [this]; norm_num
  have e : (fun w : ℂ => shellShift c + size c * w) '' Metric.closedBall 10 4 ⊆ Metric.closedBall (ringAt c).center (4 * (ringAt c).radius) := by
    rintro _ ⟨w,hw,rfl⟩
    rw [Metric.mem_closedBall, dist_eq_norm] at hw ⊢
    have : shellShift c + size c * w - (ringAt c).center = size c * (w - 10) := by simp only [shellShift, size]; ring
    change ‖shellShift c + size c * w - (ringAt c).center‖ ≤ _
    rw [this, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le, mul_comm]
    exact mul_le_mul_of_nonneg_right hw hr.le
  exact ⟨(isCompact_closedBall _ _).image (by fun_prop),fun h => hc.2.1 (e h),fun h => hc.2.2 (e h)⟩

theorem inner_closure : closure (points innerWindow) ⊆ {w : ℂ | 9/16 ≤ ‖w - 10‖ ∧ ‖w - 10‖ ≤ 23/8} :=
  by
  have hn : Continuous fun w : ℂ => ‖w - 10‖ := by fun_prop
  exact closure_minimal (fun _ h => ⟨le_of_lt h.1,le_of_lt h.2⟩) ((isClosed_le continuous_const hn).inter (isClosed_le hn continuous_const))
theorem inner_compact : IsCompact (closure (points innerWindow)) :=
  (isCompact_closedBall (10:ℂ) (23/8)).of_isClosed_subset isClosed_closure fun w hw => by
    rw [Metric.mem_closedBall, dist_eq_norm]; exact (inner_closure hw).2
theorem inner_sub : closure (points innerWindow) ⊆ (protoWindow : Set ℂ) := fun w hw => by
  have h := inner_closure hw
  exact ⟨by linarith [h.1],by linarith [h.2]⟩

theorem shell_compact (c : GridCode) : IsCompact (closure (points (shellInner c))) :=
  (isCompact_closedBall (ringAt c).center (23/8 * (ringAt c).radius)).of_isClosed_subset isClosed_closure
    (closure_minimal (fun w h => by rw [Metric.mem_closedBall, dist_eq_norm]; exact le_of_lt h.2) Metric.isClosed_closedBall)
theorem band_compact (c : GridCode) : IsCompact (shellBandOf c) := protoBand_compact.image (by fun_prop)
theorem band_sub (c : GridCode) : shellBandOf c ⊆ points (shellInner c) := by
  rintro _ ⟨w,hw,rfl⟩
  have hr := radius_pos c
  have h : 5/8 ≤ dist w 10 ∧ dist w 10 ≤ 11/4 := hw
  rw [dist_eq_norm] at h
  have e : ‖shellShift c + size c * w - (ringAt c).center‖ = (ringAt c).radius * ‖w - 10‖ := by
    have : shellShift c + size c * w - (ringAt c).center = size c * (w - 10) := by simp only [shellShift, size]; ring
    rw [this, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]
  change _ < ‖shellShift c + size c * w - (ringAt c).center‖ ∧ ‖shellShift c + size c * w - (ringAt c).center‖ < _
  rw [e]
  constructor <;> nlinarith [h.1, h.2]

theorem ratio_log (i : ℕ) : -Real.log (ratio i) = i * Real.log 2 := by rw [ratio, Real.log_inv, neg_neg, Real.log_pow]

/-! ### Couplings of explored inputs -/

theorem linked_family (hi : FieldInputMeasurable) (hC : S02.CLE4SphereLaw) (hU : S10.U6_1b) (hB : P705.BothColours) (g1 : Gap1) (g2 : Gap2) (g3 : Gap3) (g4 : Gap4)
    {Ω₀ : Type} [MeasurableSpace Ω₀] {x₀ : RawSurfaceData Ω₀} (hx : IsSurface .free x₀) {q : Kernel SurfaceInput Data} (hq : IsExploration q (I01.inputLaw x₀))
    (ht : IsTidy q (I01.inputLaw x₀)) {c : GridCode} {i : ℕ} (hc : Free c) (hl : (ringAt c).label = i) :
    ∃ Δ : ℕ → ℕ → Measure (Full × Full),
      (∀ m n, P1622.Couples (K13.jointInput x₀ q) (K13.jointInput x₀ q) (Δ m n) ∧
        ∀ᵐ r ∂Δ m n, Linked c i m r.1.1 r.2.1 ∧ P1868.SliceAlike c i r.1 r.2 ∧ (onRed r.1.1 → onRed r.2.1)) ∧
      ∀ m, K13.jointInput x₀ q ≪ Measure.sum fun n => (Δ m n).map Prod.fst := by
  have ha : size c ≠ 0 := Complex.ofReal_ne_zero.2 (radius_pos c).ne'
  obtain ⟨S,ρ,hρ,hρ0,hS,P,hP⟩ := P1627.Gap8_of (shellShift c) (size c) (ratio i) 10 4 ha (by positivity) (disk_off hc)
  obtain ⟨c1,c2⟩ := fieldsLaw_class hC hU hi hB hx
  rw [realLaw_free] at c1 c2
  have off : ∀ n, Off S (ρ n) := fun n => ⟨hρ n,hS n⟩
  choose Γ hΓ using fun n => g1 Ω₀ x₀ hx q hq ht c i hc hl S (ρ n) (off n) (P n) (hP n).1 ((hP n).2.1 ▸ c2) ((hP n).2.1 ▸ c1) ((hP n).2.2.1.trans c2) (hP n).2.2.2
  choose Γ' hΓ' using fun n => g2 Ω₀ x₀ hx q hq ht c i hc hl S (ρ n) (off n) (Γ n) (hΓ n)
  choose B G b1 b2 b3 b4 using fun m => g3 Ω₀ x₀ hx q hq ht c i hc hl S ρ off hρ0 m
  obtain ⟨B',G',b1',b2',b3',b4'⟩ := g4 Ω₀ x₀ hx q hq ht c i hc hl S ρ off hρ0
  have fin := fun n => (hΓ' n).finite
  refine ⟨fun m n => (Γ' n).restrict (Prod.fst ⁻¹' (B m n ∩ B' n)),fun m n => ⟨?_,?_⟩,fun m => ?_⟩
  · exact P1622.Couples.restrict ⟨inferInstance,(hΓ' n).left,(hΓ' n).right⟩ _
  · have h0 := ae_restrict_mem (μ := Γ' n) (measurable_fst (β := Full) ((b1 m n).inter (b1' n)))
    filter_upwards [h0,ae_restrict_of_ae (hΓ' n).alike,ae_restrict_of_ae (ae_of_ae_map measurable_snd.aemeasurable ((hΓ' n).right.ae_le (b3 m))),
      ae_restrict_of_ae (ae_of_ae_map measurable_snd.aemeasurable ((hΓ' n).right.ae_le b3'))] with r h1 h2 h3 h4
    have h5 := h2.base.fields
    rw [BallChange, ratio_log] at h5
    exact ⟨⟨h5.2 (disk 4) (hS n),h5.1,b4 m n _ h1.1 _ h3 h2,b4' n _ h1.2 _ h4 h2⟩,h2.slices,h2.base.red⟩
  · refine Measure.AbsolutelyContinuous.mk fun A hA h0 => ?_
    rw [Measure.sum_apply_eq_zero' hA] at h0
    have h1 : ∀ n, ∀ᵐ r ∂K13.jointInput x₀ q, r ∈ B m n ∩ B' n → r ∉ A := fun n => by
      have hm : MeasurableSet {r : Full | r ∈ B m n ∩ B' n → r ∉ A} := ((b1 m n).inter (b1' n)).imp hA.compl
      refine (hΓ' n).reach.ae_le ((ae_map_iff measurable_fst.aemeasurable hm).2 ?_)
      have h2 := h0 n
      rw [Measure.map_apply measurable_fst hA] at h2
      exact (ae_restrict_iff' (measurable_fst ((b1 m n).inter (b1' n)))).1 (measure_eq_zero_iff_ae_notMem.1 h2)
    refine measure_eq_zero_iff_ae_notMem.2 ?_
    filter_upwards [ae_all_iff.2 h1,b2 m,b2'] with r h2 h3 h4
    obtain ⟨n,h5,h6⟩ := (h3.and h4).exists
    exact h2 n ⟨h5,h6⟩

/-! ### The theorem -/

/-- **The repaired text of `P1868.Gap7`** from the seven pieces, `P2067.ChartsNormal` (good charts with normal codes exist; proved), the pieces of P1621 (readers) and named steps. -/
theorem StandardSlices_plan (hi : CriticalFK.I01.FieldInputMeasurable) (hC : CriticalFK.S02.CLE4SphereLaw) (h9 : CriticalFK.S08.P5_9) (h6 : CriticalFK.S10.P6_1)
    (hX : CriticalFK.I01.WholeWallExhaustion) (g1 : CriticalFK.P1899.Gap1) (g2 : CriticalFK.P1899.Gap2) (g3 : CriticalFK.P1899.Gap3) (g4 : CriticalFK.P1899.Gap4)
    (g5 : CriticalFK.P1899.Gap5) (g6 : CriticalFK.P1899.Gap6) (g7 : CriticalFK.P1899.Gap7) (e5 : CriticalFK.P2067.ChartsNormal)
    (v1 : CriticalFK.P1621.Gap1) (v2 : CriticalFK.P1621.Gap2) (v3 : CriticalFK.P1621.Gap3) (v4 : CriticalFK.P1621.Gap4) (v5 : CriticalFK.P1621.Gap5)
    (v6 : CriticalFK.P1621.Gap6) (v7 : CriticalFK.P1621.Gap7) : CriticalFK.P1899.StandardSlices := by
  intro Ω₀ _ x₀ hx₀ q hq ht c i hc hl Ω Ω' _ _ _ _ x y T T' F F' L N bx bY s1 s2 hs
  have iq := hq.markov
  have hv := P1621.PairReaders_plan hC v1 v2 v3 v4 v5 v6 v7 _ _ Ω Ω' x y _ _ _ _ L N bx bY
  have sxy : SameInput x y := s2.trans s1.symm
  have ex : K13.HasExploration (I01.inputLaw x) := ⟨q,by rw [show I01.inputLaw x = I01.inputLaw x₀ from s1]; exact hq⟩
  obtain ⟨Δ,hΔ,cΔ⟩ := linked_family hi hC h6.1 (P705.BothColours_of hC h9 h6 hX) g1 g2 g3 g4 hx₀ hq ht hc hl
  obtain ⟨D,hD,cD⟩ := e5 .free Ω x T F L bx (shellBandOf c) (shellInner c) (band_compact c) (band_sub c) (shell_compact c)
  choose E hE cE hΛ using fun e => g5 Ω Ω' x y T T' F F' L N bx bY sxy ex hv c i hc hl hs e (D e) (hD e).1 (hD e).2.1 (hD e).2.2
  refine assemble hi hx₀ bx.1 bY.1 s1 s2 (R := Linked c i) (A := fun r r' => P1868.SliceAlike c i r r' ∧ (onRed r.1 → onRed r'.1))
    (F := fun p => ∃ c' b, P1629.Normal c' ∧ SamePieces x y (shellShift c) ((ringAt c).radius : ℂ) protoBand protoWindow c' b (ptChart p.1,ptChart p.2) ∧
      SameNames L N c' b (ptChart p.1,ptChart p.2)) hΔ cΔ (fun e m => (hE e m).1) ?_ ?_ |>.imp fun Λ h => ?_
  · have h1 : ∀ᵐ ω ∂x.primary.law, ∀ e, ∀ᵐ u ∂mosaicMarkLaw, (ω,u) ∈ D e → ∃ m, (ω,u) ∈ E e m :=
      ae_all_iff.2 fun e => Measure.ae_ae_of_ae_prod (cE e)
    filter_upwards [cD,h1] with ω ⟨e,he⟩ h
    refine ⟨e,?_⟩
    by_contra hn
    push Not at hn
    refine he (measure_mono_null (t := {u | (ω,u) ∈ D e ∧ ¬∃ m, (ω,u) ∈ E e m} ∪ ⋃ m, {u | (ω,u) ∈ E e m}) (fun u hu => ?_) (measure_union_null ?_ (measure_iUnion_null hn)))
    · by_cases h' : ∃ m, (ω,u) ∈ E e m
      · exact .inr (mem_iUnion.2 h')
      · exact .inl ⟨hu,h'⟩
    · exact measure_eq_zero_iff_ae_notMem.2 ((h e).mono fun u hu hu' => hu'.2 (hu hu'.1))
  · intro e m Γ hΓ hR
    obtain ⟨Λ,l1,l2,l3,l4⟩ := hΛ e m Γ hΓ hR
    refine ⟨Λ,l1,l2,l3,?_⟩
    have hR' : ∀ᵐ p ∂Λ, Linked c i m (ptInput x p.1) (ptInput y p.2) := ae_of_ae_map samples_measurable.aemeasurable (l2.ae_le hR)
    filter_upwards [l4,g6 Ω Ω' x y T T' F F' L N bx bY sxy ex hv c i hc hl hs m Λ l1 hR',g7 Ω Ω' x y T T' F F' L N bx bY sxy ex hv c i hc hl hs m Λ l1 hR']
      with p ⟨e',hN,he,hb⟩ h6 h7
    have h6' := h6 e' he hb
    have h7' := h7 e' he hb
    obtain ⟨⟨⟨a1,⟨b1,w1⟩,k1⟩,a2,-⟩,⟨⟨-,⟨b2,w2⟩,k2⟩,-,-⟩,hw⟩ := he
    exact ⟨e'.1,e'.2,hN,⟨a1,a2,⟨mem_iUnion.2 ⟨b1,w1⟩,k1⟩,⟨mem_iUnion.2 ⟨b2,w2⟩,k2⟩,⟨closure (points innerWindow),inner_compact,inner_sub,fun r => (h6' r).2⟩,
      fun r => (h6' r).1,hw⟩,h7'⟩
  · obtain ⟨h1,h2,h3,h4,h5,h6,h7⟩ := h
    exact ⟨h1,h2,h3,h4,h5,h6,h7.mono fun r hr => ⟨hr.1.1,hr.1.2,hr.2⟩⟩

end CriticalFK.P1899
#print axioms CriticalFK.P1899.StandardSlices_plan
