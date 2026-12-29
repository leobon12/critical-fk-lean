import CriticalFK.P1622Assembly
import CriticalFK.P44CouplingFields

/-! PLAN for `P1622.TwinWeyl` (`K13.PairWeyl`, repaired): the eight open pieces, which do not use each other, and the assembly.
Order of the argument: one exploration for both surfaces (1); the two trees then agree (2 to 4); a good chart of x (5) has a twin in y (6); twins have the same places (7) and names (8).
Assembly: couplings of explored inputs become couplings of linked inputs (`linked_family`), of samples (`P1622Assembly.sample_family`), of points with charts (`chart_family`); they are glued to one
coupling over P (`one_side`); x and y change places, and the mean of the two couplings reaches almost every sample of x and of y (now in `P1995Weyl`). -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1622
open I01 P701 P1621 P598

/-- One exploration for two surfaces. For every n there is a coupling of explored inputs over P with `SharedEnds n`, without new null sets, which reaches almost every explored input of
x together with almost every partner of its fields. Idea: given the fields, marked sphere and central loop of x and of y have the class of `sphereMarkedLaw`
(`K13.surface_class`), so take the same central loop; J' given these has one law for both (`IsExploration.field`), take the same J'. The number of a caller depends on J' and the root only, and
the two charts of a caller differ by a Moebius map. On a rim the length of y is that of x times the density exp f (`S14.BoundaryRemeasure`, proved in P320), and f is constant on U: so callers
inside O have the same law of ends; in V the targets have the same law in their order; finitely many callers cross from V to the outside of O; for the first n ends the
laws are equivalent. ρ likewise. Files: P1622Rel, P1622Lift, K13Defs, K13OneLaw, P1853Ends, P1853Seen, P320. -/
def Gap1 : Prop := ForPairs fun x y _ _ t => ∀ q q', K13.IsExploration q (inputLaw x) → K13.IsExploration q' (inputLaw y) →
  ∀ U O V : Window, Inside O U → Inside V O → ∀ (P : Measure (Fields × Fields)) [IsProbabilityMeasure P],
    P.map Prod.fst ≪ fieldsLaw x → P.map Prod.snd ≪ fieldsLaw y → (∀ᵐ p ∂P, FieldsLinked t U p) →
    ∀ n : ℕ, ∃ Γ : Measure (Explored × Explored), Couples (K13.jointInput x q) (K13.jointInput y q') Γ ∧
      Γ.map (Prod.map fieldsAt fieldsAt) ≪ P ∧ (∀ᵐ r ∂Γ, SharedEnds V O n r.1.2 r.2.2) ∧
      Covers P (K13.jointInput x q) fieldsAt fieldsAt fun _ : Unit => Γ

/-- The first m addresses. If enough ends are shared, the first m addresses of the tree of x are addresses of the tree of y with the same route on the sphere. Idea:
induction over addresses with `K13.IsTour` (`Child`, `Names`): the visit of a has a caller and a goal, read from x alone; if both are below n, the branch of y to this goal is the
branch of x with another time (`P1864.branch_similar`: branches depend on J' up to the clock), so θ is the change of the clock, and the children are the same disks; only their
numbers, which are ranks by size, differ. Order of labels: lengths on one rim are increasing functions of each other. n is the maximum of the numbers of callers, goals and labels
which the first m addresses use, a Borel function of the exploration up to null sets (as in `K13.determines_countable`). Files: P1622Rel, K13Defs, P1853Tour, P1853Pair, P1853Node, P1864. -/
def Gap2 : Prop := ∀ m : ℕ, FromShared fun _ _ => Skeleton m

/-- Rings and passages in W. Those of x are those of y in the unit t. Idea: the loops of J' are the same; a caller which has a passage in W lies in O, or crosses from V to the outside of O, or
is one of finitely many large callers around V, which have numbers below n for n large (this fixes n). In each case the route in W is the same: goals and targets in V agree in
their order. The clock of a passage in W is the number of small jumps, read from lengths in U, so times and lengths are divided by t (S14.WeightedJumpClock and S14.PositiveJumpClock, P320; `P1624.route_convert`).
Children inside W are callers inside O, or cells of crossing callers with targets in V: same trees up to the numbers of the labels (`normalTree`). Files: P1622Rel, P598Tree, K13Defs,
P1853Tour, P1864, P1863Size. Named steps: S10.L6_5, S11.P6_11. -/
def Gap3 : Prop := FromShared fun t W => RoutesAgree t (points W)

/-- Remaining cells inside W. If what is left of a caller of x lies in W, it is what is left of a caller of y, with the same labels in their order, lengths divided by t, areas by t², and the
same trees below. Idea: as Gap3, but to the end of the route: a cell in W has only labels in V, their order is shared (`localTarget`), and by recursion over addresses all callers in the cell
are callers inside O with the same ends or cells of the same caller. Sizes of jumps have the common factor 1/t, so the numbers of children agree. Lengths and areas are local
functions of the field with the factors exp f and exp 2f (S04.L4_5). Files: P1622Rel, P598Tree, K13Defs, P1853Tour, P1853Pair, P1863Size, P1624Assembly (`node_ext`). Named steps: S04.L4_5, S11.C6_15. -/
def Gap4 : Prop := FromShared fun t W => EndsAgree t (points W)

/-- Good charts exist on surfaces of every kind: almost every sample has a chart whose block covers K and stays in W, for a set of marks of positive mass. For random sizes this is `P598.Gap2` (its idea:
`I01.L7_6_retention_actual`, `L7_6_reservoir_actual`, `ExplorationMesh`, `FiniteChartCompilation`, `I01.L7_11`), made Borel by `I01.ChartsFromInput` as in `P598.reading_exists`; for
exact sizes the same proof with the exact-size forms of the steps (`IsUnitChartExtraction`), or by absolute continuity of finite charts. Files: P598Plan, P598Reading, P599Charts. -/
def Gap5 : Prop := ∀ (κ : SurfaceKind) (Ω : Type) [MeasurableSpace Ω] [StandardBorelSpace Ω] (x : RawSurfaceData Ω) (T : CostUnits) (F : LocalReaders) (L : BlockLimits Ω),
  IsSurfaceBlocks κ x T F L → ∀ (K : Set ℂ) (W : Window), IsCompact K → K ⊆ points W → IsCompact (closure (points W)) →
    ∃ D : LocalChartType → Set (Ω × MosaicMarks), (∀ e, MeasurableSet (D e) ∧ ∀ p ∈ D e, Good .marks x K (points W) e p) ∧
      ∀ᵐ ω ∂x.primary.law, ∃ e, mosaicMarkLaw {u | (ω,u) ∈ D e} ≠ 0

/-- Twins. A good chart e of x uses finitely many addresses and labels, say below m. Over inputs which are linked up to m there are charts e' of y, with marks which have a density, of the same local type and
with the same whole pieces in the block. Idea: request by request, take φ a for the address a; a child is selected by face, cutoff and rank, so choose in y a cutoff between two sizes and the right rank
(countably many codes e', hence no measurable choice is needed: cut Γ into countably many parts). Cuts of the pieces of the block go to the times of `SamePassage` (in W the change of time is a shift
in the unit t, so the marks keep a density); the other cuts need only the right order, an open set of marks. The rows of the chart are read from the order of cuts, labels and arcs, so lattice and
layout are the same (`SameLocal`; moved cutoffs: `P887.moveCode`, `P887.same_refl`). Stable charts of y: `P551.ChartCodeStabilizes_of`. Covering of K: the whole pieces are the same. Files: P1622Rel, P887Twins, P551, P591Cut,
P598Reading, I01DefsChartCuts. Named steps: I01.ChartsFromInput, I01.L7_11. -/
def Gap6 : Prop := ForPairs fun x y _ _ t => ∀ U W : Window, Inside W U → ∀ K : Set ℂ, IsCompact K → K ⊆ points W →
  ∀ (e : LocalChartType) (G : Set (_ × MosaicMarks)), MeasurableSet G → (∀ p ∈ G, Good .marks x K (points W) e p) →
    ∃ E : ℕ → Set (_ × MosaicMarks), (∀ m, MeasurableSet (E m) ∧ E m ⊆ G) ∧
      (∀ᵐ p ∂x.primary.law.prod mosaicMarkLaw, p ∈ G → ∃ m, p ∈ E m) ∧
      ∀ m Γ, Couples (surfaceLaw .marks x) (surfaceLaw .marks y) Γ → (∀ᵐ r ∂Γ, Linked t U W m (fieldInput x r.1) (fieldInput y r.2)) →
        ∃ Λ, Couples (ptLaw x) (ptLaw y) Λ ∧ Λ.map samples ≪ Γ ∧
          Γ.restrict {r | mosaicMarkLaw {u | (r.1.1,u) ∈ E m} ≠ 0} ≪ Λ.map samples ∧
          ∀ᵐ q ∂Λ, ∃ e', TwinCharts x y K W e e' (ptChart q.1,ptChart q.2)

/-- Places of twins: all refined pieces are the same sets, and lie in the closure of W. Idea: whole piece k is a passage, a part of a ring, or a remaining cell. The passage of y with this set is the partner of the
passage of x in `SamePassage` (a simple curve; it is not run backwards, `S07.P5_3`), the change of time is a shift in the unit t, so equal fractions give equal parts; equal lengths of arcs on a ring;
the entries of the block are the children of its sweeps, ordered by size, and the terminals; below an entry the trees and places agree by `SameChild`, `SameEnd`. The limits of the finite pieces are those
of the trees as in P591Cut. A part lies in the closed whole piece, and that lies in W by `PlacesInside`. Files: P1622Rel, P598Tree, P591Cut, P1624Defs, I01DefsActualSurface (`refinedCell`). Named steps: I01.ChartsFromInput, S07.P5_3. -/
def Gap7 : Prop := TwinsHave fun x y _ _ W e e' q =>
  ∀ r, pieceSet y e'.1 e'.2 q.2 r = pieceSet x e.1 e.2 q.1 r ∧ pieceSet y e'.1 e'.2 q.2 r ⊆ pt '' closure (points W)

/-- Names of twins: the entries of the two blocks have the same modes, and the trees below them the same signs, sources and labels. Idea: as in Gap7 entry i of x and entry i of y are partners: a child in a passage
(`KidMatch`, `SameChild`: equal modes and trees after `normalMode`, `normalTree`) or a remaining cell (`SameEnd`: sources, labels in their order `kept`). `entryData` numbers the labels inside the entry, so the
numbers which the labels had in the whole tree drop out, and `nodeNames` forgets lengths, areas and times. Files: P1622Rel, P598Tree, P591Cut, P560Subtrees, I01DefsBlockSamples (`entryData`).
Named steps: I01.ChartsFromInput, S08.P5_11. -/
def Gap8 : Prop := TwinsHave fun _ _ L N _ e e' q => TwinNames L N e e' q

section Pair
variable {κ κ' : SurfaceKind} {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] [StandardBorelSpace Ω] [StandardBorelSpace Ω']
  {x : RawSurfaceData Ω} {y : RawSurfaceData Ω'} {T T' : CostUnits} {F F' : LocalReaders} {L : BlockLimits Ω} {N : BlockLimits Ω'} {t : ℝ}

theorem linked_family (hi : FieldInputMeasurable) (g1 : Gap1) (g2 : Gap2) (g3 : Gap3) (g4 : Gap4) (hx : IsSurfaceBlocks κ x T F L) (hy : IsSurfaceBlocks κ' y T' F' N)
    (ex : K13.HasExploration (inputLaw x)) (ey : K13.HasExploration (inputLaw y)) (hv : ∃ V : ViewReaders, V.IsBorel ∧ V.Reads x L ∧ V.Reads y N)
    (ht : 0 < t) (hr : Tendsto (fun j => y.primary.scale j / x.primary.scale j) atTop (𝓝 t)) {U O V W : Window} (hO : Inside O U) (hV : Inside V O) (hW : Inside W V)
    (P : Measure (Fields × Fields)) [IsProbabilityMeasure P] (p1 : P.map Prod.fst ≪ fieldsLaw x) (p2 : P.map Prod.snd ≪ fieldsLaw y) (hP : ∀ᵐ p ∂P, FieldsLinked t U p) (m : ℕ) :
    ∃ Δ : ℕ → Measure (FieldInput × FieldInput), (∀ n, Couples (fieldInputLaw .marks x) (fieldInputLaw .marks y) (Δ n) ∧ (Δ n).map (Prod.map readFields readFields) ≪ P ∧
      ∀ᵐ v ∂Δ n, Linked t U W m v.1 v.2) ∧ Covers P (fieldInputLaw .marks x) readFields readFields Δ := by
  obtain ⟨q,hq⟩ := ex
  obtain ⟨q',hq'⟩ := ey
  have ex : K13.HasExploration (inputLaw x) := ⟨q,hq⟩
  have ey : K13.HasExploration (inputLaw y) := ⟨q',hq'⟩
  have i1 := hq.markov
  have i2 := hq'.markov
  have i3 := (hi _ _ x hx.1 .marks (by decide)).1
  have i4 := (hi _ _ y hy.1 .marks (by decide)).1
  have i5 : IsFiniteMeasure (fieldInputLaw .marks x) := by unfold fieldInputLaw; infer_instance
  have i6 : IsFiniteMeasure (fieldInputLaw .marks y) := by unfold fieldInputLaw; infer_instance
  have i7 : IsFiniteMeasure (K13.jointInput x q) := by unfold K13.jointInput; infer_instance
  have e1 : (K13.jointInput x q).map Prod.fst = fieldInputLaw .marks x := Measure.fst_compProd _ _
  have e2 : (K13.jointInput y q').map Prod.fst = fieldInputLaw .marks y := Measure.fst_compProd _ _
  obtain ⟨B2,S2,b2,c2,s2,r2⟩ := g2 m κ κ' Ω Ω' x y T T' F F' L N t hx hy ex ey hv ht hr q q' hq hq' U O V W hO hV hW
  obtain ⟨B3,S3,b3,c3,s3,r3⟩ := g3 κ κ' Ω Ω' x y T T' F F' L N t hx hy ex ey hv ht hr q q' hq hq' U O V W hO hV hW
  obtain ⟨B4,S4,b4,c4,s4,r4⟩ := g4 κ κ' Ω Ω' x y T T' F F' L N t hx hy ex ey hv ht hr q q' hq hq' U O V W hO hV hW
  choose Γ hΓ f1 sh cov using g1 κ κ' Ω Ω' x y T T' F F' L N t hx hy ex ey hv ht hr q q' hq hq' U O V hO hV P p1 p2 hP
  let C : ℕ → Set Explored := fun n => upTo B2 n ∩ upTo B3 n ∩ upTo B4 n
  have hC : ∀ n, MeasurableSet (C n) := fun n => ((upTo_measurable b2 n).inter (upTo_measurable b3 n)).inter (upTo_measurable b4 n)
  have cC : ∀ᵐ r ∂K13.jointInput x q, ∃ n, r ∈ C n := by
    filter_upwards [c2,c3,c4] with r ⟨n2,h2⟩ ⟨n3,h3⟩ ⟨n4,h4⟩
    exact ⟨n2 + n3 + n4,⟨mem_iUnion₂.2 ⟨n2,by omega,h2⟩,mem_iUnion₂.2 ⟨n3,by omega,h3⟩⟩,mem_iUnion₂.2 ⟨n4,by omega,h4⟩⟩
  let Γ' : ℕ → Measure (Explored × Explored) := fun n => (Γ n).restrict (Prod.fst ⁻¹' C n)
  have hΓ' : ∀ n, Couples (K13.jointInput x q) (K13.jointInput y q') (Γ' n) := fun n => (hΓ n).restrict _
  have cov' : Covers P (K13.jointInput x q) fieldsAt fieldsAt Γ' :=
    (covers_restrict (Γ := fun n (_ : Unit) => Γ n) cov hC cC).reindex fun p => ⟨p.1,Measure.AbsolutelyContinuous.rfl⟩
  have hF : Measurable (fieldsAt) := readFields_measurable.comp measurable_fst
  have link : ∀ n, ∀ᵐ r ∂Γ' n, Linked t U W m r.1.1 r.2.1 := fun n => by
    have a1 : ∀ᵐ r ∂Γ n, FieldsLinked t U (fieldsAt r.1,fieldsAt r.2) := ae_of_ae_map (hF.prodMap hF).aemeasurable ((f1 n).ae_le hP)
    have a2 := ae_restrict_mem (μ := Γ n) (measurable_fst (β := Explored) (hC n))
    filter_upwards [ae_restrict_of_ae a1,ae_restrict_of_ae (sh n),a2,(hΓ' n).snd_ae s2,(hΓ' n).snd_ae s3,(hΓ' n).snd_ae s4] with r h1 h2 h3 h5 h6 h7
    obtain ⟨⟨m2,m3⟩,m4⟩ := h3
    obtain ⟨j2,l2,m2⟩ := mem_iUnion₂.1 m2
    obtain ⟨j3,l3,m3⟩ := mem_iUnion₂.1 m3
    obtain ⟨j4,l4,m4⟩ := mem_iUnion₂.1 m4
    exact ⟨h1,r2 j2 _ m2 _ h5 h1 (h2.mono l2),r3 j3 _ m3 _ h6 h1 (h2.mono l3),r4 j4 _ m4 _ h7 h1 (h2.mono l4)⟩
  refine ⟨fun n => (Γ' n).map (Prod.map Prod.fst Prod.fst),fun n => ⟨?_,?_,?_⟩,?_⟩
  · rw [← e1, ← e2]; exact (hΓ' n).map measurable_fst measurable_fst
  · rw [Measure.map_map (readFields_measurable.prodMap readFields_measurable) (measurable_fst.prodMap measurable_fst)]
    exact (Measure.restrict_le_self.absolutelyContinuous.map (hF.prodMap hF)).trans (f1 n)
  · have := (hΓ' n).finite
    exact P192.ae_map_push (P := fun v : FieldInput × FieldInput => Linked t U W m v.1 v.2) (measurable_fst.prodMap measurable_fst) (link n)
  · rw [← e1]
    exact covers_push measurable_fst measurable_fst readFields_measurable cov'

theorem samples_measurable : Measurable (samples (Ω := Ω) (Ω' := Ω')) := measurable_fst.fst.prodMk measurable_snd.fst

/-- What the coupling has to show at a pair of points. -/
def Fits (x : RawSurfaceData Ω) (y : RawSurfaceData Ω') (L : BlockLimits Ω) (N : BlockLimits Ω') (K : Set ℂ) (U : Window) (q : Pt Ω × Pt Ω') : Prop :=
  ∃ e e', TwinPieces x y 0 1 K U e e' (ptChart q.1,ptChart q.2) ∧ TwinNames L N e e' (ptChart q.1,ptChart q.2)

theorem fits_of {K : Set ℂ} {U W : Window} (hW : Inside W U) {q : Pt Ω × Pt Ω'} {e e' : LocalChartType} (hN : P1629.Normal e.1 ∧ P1629.Normal e'.1) (h : TwinCharts x y K W e e' (ptChart q.1,ptChart q.2))
    (h7 : ∀ r, pieceSet y e'.1 e'.2 (ptChart q.2) r = pieceSet x e.1 e.2 (ptChart q.1) r ∧ pieceSet y e'.1 e'.2 (ptChart q.2) r ⊆ pt '' closure (points W))
    (h8 : TwinNames L N e e' (ptChart q.1,ptChart q.2)) : Fits x y L N K U q := by
  obtain ⟨⟨⟨s1,⟨b1,w1⟩,k1⟩,r1,-⟩,⟨⟨s2,⟨b2,w2⟩,k2⟩,r2,-⟩,hl,hw⟩ := h
  have e0 : (fun w : ℂ => 0 + 1 * w) '' K = K := by simp
  refine ⟨e,e',⟨⟨s1,r1,hN.1⟩,⟨s2,r2,hN.2⟩,hl,⟨mem_iUnion.2 ⟨b1,w1⟩,?_⟩,⟨mem_iUnion.2 ⟨b2,w2⟩,k2⟩,⟨closure (points W),hW.1,hW.2,fun r => (h7 r).2⟩,fun r => ?_,fun k => ?_⟩,h8⟩
  · rw [e0]; exact k1
  · rw [affine_id]; exact (h7 r).1
  · rw [affine_id]; exact hw k

end Pair

/-! x and y change places. -/

theorem weyl_symm {t : ℝ} {U : Window} {p : Fields × Fields} (h : FieldsLinked t U p) : FieldsLinked t⁻¹ U p.swap := by
  obtain ⟨h1,f,⟨f1,⟨C,f2⟩,f3⟩,h2⟩ := h
  refine ⟨h1.symm,fun z => -f z,⟨f1.neg,⟨-C,?_⟩,fun z hz => by change -f z = _; rw [f3 z hz, Real.log_inv]⟩,?_⟩
  · have e : (fun z => -f z - -C) = -fun z => f z - C := by funext z; simp only [Pi.neg_apply]; ring
    rw [e]; exact f2.neg
  · rw [P44.regular_neg (f1.continuous.locallyIntegrable.locallyIntegrableOn _)]
    change p.1.1 = p.2.1 + _
    rw [h2]; abel

section Swap
variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] {x : RawSurfaceData Ω} {y : RawSurfaceData Ω'} {L : BlockLimits Ω} {N : BlockLimits Ω'}

theorem sameLocal_symm {e e' : LocalChartType} (h : SameLocal e e') : SameLocal e' e :=
  ⟨h.1.symm,h.2.1.symm,h.2.2.1.symm,h.2.2.2.1.symm,h.2.2.2.2.1.symm,h.2.2.2.2.2.1.symm,h.2.2.2.2.2.2.symm⟩

theorem fits_swap {K : Set ℂ} {U : Window} {q : Pt Ω' × Pt Ω} (h : Fits y x N L K U q) : Fits x y L N K U q.swap := by
  obtain ⟨e',e,⟨h1,h2,h3,h4,h5,⟨C,c1,c2,c3⟩,h7,h8⟩,n1,n2⟩ := h
  have e0 : (fun w : ℂ => 0 + 1 * w) '' K = K := by simp
  rw [e0] at h4
  simp only [affine_id, preimage_id] at h7 h8
  refine ⟨e,e',⟨h2,h1,sameLocal_symm h3,?_,h4,⟨C,c1,c2,fun r => ?_⟩,fun r => ?_,fun k => ?_⟩,n1.symm,fun i a => (n2 i a).symm⟩
  · rw [e0]; exact h5
  · have := c3 r; rw [h7 r] at this; exact this
  · rw [affine_id]; exact (h7 r).symm
  · rw [affine_id]; exact (h8 k).symm

theorem lift_swap {P : Measure (Fields × Fields)} {M : Measure (Pt Ω' × Pt Ω)} (hi : FieldInputMeasurable) {κ κ' : SurfaceKind} (hx : IsSurface κ x) (hy : IsSurface κ' y)
    (h : IsLift y x (P.map Prod.swap) M) : IsLift x y P (M.map Prod.swap) := by
  have i1 := h.prob
  have l1 : (M.map Prod.swap).map Prod.fst ≪ ptLaw x := by rw [Measure.map_map measurable_fst measurable_swap]; exact h.right
  have l2 : (M.map Prod.swap).map Prod.snd ≪ ptLaw y := by rw [Measure.map_map measurable_snd measurable_swap]; exact h.left
  have hm := fields_aem hi hy hx h
  refine ⟨(Measure.isProbabilityMeasure_map_iff measurable_swap.aemeasurable).2 inferInstance,?_,l1,l2⟩
  have hs : AEMeasurable (fun q : Pt Ω × Pt Ω' => (ptFields x q.1,ptFields y q.2)) (M.map Prod.swap) :=
    (MeasurableEquiv.prodComm.measurableEmbedding.aemeasurable_map_iff (μ := M) (g := fun q : Pt Ω × Pt Ω' => (ptFields x q.1,ptFields y q.2))).2
      (measurable_swap.comp_aemeasurable hm)
  rw [AEMeasurable.map_map_of_aemeasurable hs measurable_swap.aemeasurable]
  have e1 : ((fun q : Pt Ω × Pt Ω' => (ptFields x q.1,ptFields y q.2)) ∘ Prod.swap) = Prod.swap ∘ fun q : Pt Ω' × Pt Ω => (ptFields y q.1,ptFields x q.2) := rfl
  rw [e1, ← AEMeasurable.map_map_of_aemeasurable measurable_swap.aemeasurable hm, h.fields, Measure.map_map measurable_swap measurable_swap]
  simp

/-- The mean of two lifts of P. -/
theorem lift_mean (hi : FieldInputMeasurable) {κ κ' : SurfaceKind} (hx : IsSurface κ x) (hy : IsSurface κ' y) {P : Measure (Fields × Fields)} {M M' : Measure (Pt Ω × Pt Ω')}
    (h : IsLift x y P M) (h' : IsLift x y P M') : IsLift x y P ((2⁻¹ : ℝ≥0∞) • M + (2⁻¹ : ℝ≥0∞) • M') := by
  have a1 := fields_aem hi hx hy h
  have a2 := fields_aem hi hx hy h'
  have i1 := h.prob
  have i2 := h'.prob
  refine ⟨⟨?_⟩,?_,?_,?_⟩
  · simp [ENNReal.inv_two_add_inv_two]
  · rw [AEMeasurable.map_add₀ (a1.smul_measure _) (a2.smul_measure _), Measure.map_smul, Measure.map_smul, h.fields, h'.fields, ← add_smul, ENNReal.inv_two_add_inv_two, one_smul]
    exacts [a2,a1]
  · rw [Measure.map_add _ _ measurable_fst, Measure.map_smul, Measure.map_smul]
    exact (Measure.smul_absolutelyContinuous.trans h.left).add_left (Measure.smul_absolutelyContinuous.trans h'.left)
    all_goals exact measurable_fst.aemeasurable
  · rw [Measure.map_add _ _ measurable_snd, Measure.map_smul, Measure.map_smul]
    exact (Measure.smul_absolutelyContinuous.trans h.right).add_left (Measure.smul_absolutelyContinuous.trans h'.right)
    all_goals exact measurable_snd.aemeasurable

end Swap

/-! In its place: `P1995.weyl_of_rooted`. -/

end CriticalFK.P1622
