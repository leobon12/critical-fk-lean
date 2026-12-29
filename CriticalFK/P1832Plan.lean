import CriticalFK.P1832Main
import CriticalFK.P1831Assemble

/-! PLAN of P1832. Goal: `P1831.Gap7'`, the corrected text of `P704.Gap7`. By the way also `P1831.Gap6'`.
Route: with the clause of K13 the tree of a surface is an exploration of its sphere. (1) The history converges to `limitHistory v e ρ` (v the
embedded input, e the extra pool, ρ the root point): Gap1 to Gap4. (2) Two explorations with the same limit history have the same tree and
cells: Gap5 to Gap7 and the deterministic `tour_same` (P1832Tour, proved). (3) So tree and cells are one Borel function of the limit of the
histories, and everything which they show is settled (`settled_of_exploration`, P1832Main, proved). No induction over settled nodes is needed. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1832
open I01 P704 K13

/-- A statement about all surfaces whose tree is an exploration of the sphere. -/
def ForSurfaces (Q : ∀ (Ω : Type) [MeasurableSpace Ω], RawSurfaceData Ω → Prop) : Prop :=
  ∀ (κ : SurfaceKind) (Ω : Type) [MeasurableSpace Ω] (x : RawSurfaceData Ω), IsSurface κ x → MarksNear x → HasExploration (inputLaw x) → Q Ω x

/-- Area, blue area, central loop and signed loops of the finite history; they do not depend on unit and pool. -/
def finiteScene (z : PalmSample) :
    (ST1.AreaMeasure × FiniteMeasure ST1.Sphere) × (ST3.Loop × (ST3.LoopCollection × ST3.LoopCollection)) :=
  (P704.history 0 z fun _ => (0,fun _ => 0)).1

/-- THE CLAUSE OF K13 FOR SURFACES. Before that it
should not be started: nothing in `IsSurface` ties the tree to the sphere (P1621, P1759, P1761). -/
def Gap0 : Prop :=
  ∀ (κ : SurfaceKind) (Ω : Type) [MeasurableSpace Ω] (x : RawSurfaceData Ω), IsSurface κ x → MarksNear x → HasExploration (inputLaw x)

/-- SCENE. Area, blue area, central loop and signed loops converge in probability, and their limit is measurable. Idea: `x.SpatialComparison` gives area,
loops (`S09.FullLoopComparison`) and central loop in the chart `sphere`; `P1830.coordinate_eq` and `MarksNear` move this to the uniformized maps and the
chart `marks` (as in `P1830.approach_along`; `MarksNear` gives almost sure convergence along a subsequence). Blue side: the central loop has area 0,
`P1702.Ready.sides_real` is the model. SIGNS: a loop of the finite map with sign s which stays large bounds the cell of a positive caller with
direction s (`I01.callerDirection`), at an address from a finite set; `PrimaryLabels` gives the bits of the node, `PrimaryCellComparison` and the clause of
K13 (placed cell = closed cell of the visit, bounded by the loop) give the limit loop; compare `P1702.Ready.addresses`, `Ready.loops`. Loops have
multiplicity one, so two signs never meet. MEASURABLE: area, sides (`P170.measurableSet_side`), `P704.gaugeLoop_measurable`; the signed loops as an almost sure limit
of functions of the codes of the cells, or through `P189.borel_version`. -/
def Gap1 : Prop := ForSurfaces fun _ _ x =>
  SubLimit x.primary.law (fun j ω => finiteScene (x.primary.finite j ω)) (fun ω => limitScene (surfaceInput x ω)) ∧
    AEMeasurable limitScene (inputLaw x)

/-- POOL. The seeds which the fresh callers read converge to those which the limit tree shows. Idea: `PrimaryLabels`: sources, target seeds and nodes converge
almost surely. A finite caller is fresh with positive perimeter if its node has the seed as source, else the source of the node is 0
(`I01.callerNode`); the limit of fresh sources is not 0, because the seed of a fresh address is uniform (`P1829`, the law of `poolOf`, with
Borel-Cantelli along a subsequence). Target: a label of a fresh node is (⌊s p⌋ + ⌊t p⌋ mod p)/p (`I01.freshCaller`, `cyclicSlot`), p → ∞ since the limit
perimeter of a fresh node is positive (`P1160.exact_good`, `P594`); so t = fract (label - s), because almost surely t < 1. The topology of the pool is that of
a product, so single addresses and entries are enough. -/
def Gap2 : Prop := ForSurfaces fun _ _ x =>
  SubLimit (pooledLaw x) (fun j p => poolOf (x.primary.finite j p.1) p.2) fun p => limitPool (x.primary.limit p.1).tree p.2

/-- START. The place of the marked link converges to the root point ρ of the exploration (ρ is a function of the input, although it is drawn with D).
Idea: slot 0 of both root disks is the marked link (`I01.embeddedCut`, `RingInOriginal`). Finite side: for small δ the slots of the central ring between the
fractions -δ and δ have a small image, by `RingMesh` (in `I01.ExplorationMesh`) with `x.SpatialComparison` and `MarksNear`; the pieces of the ring which the
descendants of the blue root cut off at these labels converge with their cells. Limit side: ρ is touched by the visit [] (`K13.Visit.Enters`) and the label of a point of the
rim is its length from ρ, so the closed cells of the same descendants contain ρ. Let δ → 0. A cell at labels [u,v] with u < 0 < v is found by going down
at the pieces which keep slot 0; fresh pieces have their own slot 0 at the trunk of the parent. -/
def Gap3 : Prop := ForSurfaces fun Ω _ x =>
  ∀ (q : Kernel Input Data), IsExploration q (inputLaw x) → ∀ (E : Ω → Input) (hE : Measurable E), surfaceInput x =ᵐ[x.primary.law] E →
    SubLimit (x.primary.law ⊗ₘ q.comap E hE) (fun j w => P1831.startPoint (x.primary.finite j w.1)) fun w => w.2.2

/-- MEASURABLE. The finite history is measurable in map, tape, marks, marked link and extra seeds. Idea: `P704.finite_measurable`; there are countably many maps and links
(`P1311`, sigma type), so fix map and link. The uniformization is Borel in marks and point (`P266.uniformizationMeasurable`) and continuous in
the point, so a measurable map into C(sphere, sphere). Area, blue area, loops are images of fixed sets and measures under this map; `simpleLoop` agrees
with the loop of a parametrization (`P266.loop_of_trace`). Signs and seeds: `P659.loopSign_measurable`, `P1829.pool_measurable`. The same is needed in `P1830.Gap1` (use
its lemmas if they are there). -/
def Gap4 : Prop :=
  ∀ (κ : SurfaceKind) (Ω : Type) [MeasurableSpace Ω] (x : RawSurfaceData Ω), IsSurface κ x → ∀ j, AEMeasurable (P1831.historyAt x j) (pooledLaw x)

/-- WHAT THE SCENE SHOWS. Two typical explorations with the same area, blue area, central loop, signed loops and height have the same real field and loops, the
same bits at all sides of loops, and the same two roots. Idea: only continuum. FIELD: the area measure determines the state almost surely
(`P705.StateFromArea_of P1437.sphere_area_input`). LOOPS: every loop of the sphere is found by the tour: it bounds the cell of a positive visit, since no loop
lies in a branch or a nested sequence of cells (`K13.Realizes`, second clause, and the mesh of the cells). So the loops are the sum of both signed
collections, and the bit of the side away from the central loop is the sign (`Visit.Enters`, `Shows.sign`); the other side of a wall has the
opposite bit (`S07.LabelRule`). ROOTS: `Realizes.central`, colour of the walls from the clause `field` of `IsExploration` (`I01.paintSample`), blue side from the
blue area. Regions of callers are open sides of simple loops. -/
def Gap5 : Prop := Generic fun r r' => limitScene r.1 = limitScene r'.1 → r.1.2.1.2 = r'.1.2.1.2 → SameView r r' ∧ SameSides r r' ∧ SameRoots r r'

/-- RIMS. For the same caller lengths of arcs and areas are the same; and source and targets of a fresh visit are determined by touching point, source number
and labels. Idea: both charts of the caller are charts of one domain of the sphere (`S11.ValidQuantumChart`), so they differ by a Möbius map of the
disk, and the disk of one is the image of the other (`Pulls` for the same real field; `P157.move_ae`, `K13.BirthMarginal` for the class of
the law). A typical rim measure has no atoms, full support and finite mass, so `S04.lengthTurn` from a fixed point is injective. At time 0 the two
sides of a branch are the two arcs from the source to the target (P185), so the label minus the source number is the length from
source to target. Source number 0 means source = touching point; the source is drawn by length, independently of what comes before the visit (clause `fresh`),
so this has probability 0 at each address. -/
def Gap6 : Prop := Generic fun r r' => Off r ∧ (SameView r r' → (∀ n n', SameCaller r r' n n' → SameSize r r' n n') ∧ SameStart r r')

/-- BRANCHES. For the same caller with the same source and targets the branches are the same on the sphere: length path, trunk at the jumps, disks which are cut off.
Idea: page 63, the exploration is a Borel function of the signed layer of loops: `S44.Q13_layer` (proved: `P465.Q13_layer_of`; its form for pairs is
`P465.geometry_determined`, `P465.paths_determine`). The layer of the caller is the outermost loops inside its region, with the bits of `SameSides`; for returns (kind 2) use
`S10.P6_7`. Change of chart by a Möbius map: `S44.Q13_transport`, `S44.R_coupling`, P185, P650. Marks are fresh (`S44.Q13_fresh`), callers and targets are countably many. -/
def Gap7 : Prop := Generic fun r r' => SameView r r' → SameSides r r' →
  ∀ n n', SameCaller r r' n n' → SameEnds r r' n n' → ∀ k, SameBranch r r' n n' k

/-- CELLS. The limit of the finite cells is the closed cell of the visit. Idea: `trueCell` ⊆ placed cell is `PrimaryCellComparison` (the placed cell is closed;
`I01.primaryPlaces` codes the closure). Other inclusion: by K13 the placed cell is `core`, the limit of the placed cells of late descendants; their
diameters tend to 0 (cells of visits), each of them contains a point of the limit of its finite cells (these are nonempty: node present, `PrimaryLabels`), and
finite cells of descendants lie in the finite cell (`P1702.flag_cell`, `P1160`). Only for `Gap6'` and `Gap7'`; the trees alone do not need it. -/
def Gap8 : Prop := ForSurfaces fun _ _ x => ∀ᵐ ω ∂x.primary.law, ∀ a,
  trueCell x a ω = frame (x.sphere ω).1 '' placed (surfaceInput x ω) a

/-! Measurable readings of a node. -/

/-- Label number i of a node or of no node. -/
def slotLabel (i : ℕ) : Unit ⊕ S12.PrimaryNode → ℝ := Sum.elim (fun _ => 0) fun p => labelOf p i

theorem nodeSource_measurable : Measurable I01.nodeSource := by
  have h : I01.nodeSource = Sum.elim (fun _ => (0 : ℝ)) fun v : S12.PrimaryNode => v.2.2.2.1 := by funext v; cases v <;> rfl
  rw [h]
  exact Measurable.sumElim measurable_const (by fun_prop)

theorem slotLabel_measurable (i : ℕ) : Measurable (slotLabel i) := by
  refine Measurable.sumElim measurable_const ?_
  have h1 : Measurable fun p : S12.PrimaryNode => p.2.2.2.2.2.2.2.1 i := (measurable_pi_apply i).comp (by fun_prop)
  have h2 : Measurable (Sum.elim (fun _ => 0) id : Unit ⊕ ℝ → ℝ) := Measurable.sumElim measurable_const measurable_id
  exact h2.comp h1

theorem limitPool_eq (T : S12.PrimaryInput) (e : Pool) (a : S12.Address) : limitPool T e a =
    if I01.nodeSource (T a) = 0 then e a else (I01.nodeSource (T a),fun i => Int.fract (slotLabel i (T a) - I01.nodeSource (T a))) := by
  unfold limitPool
  cases h : T a with
  | inl u => exact (ite_eq_left (show I01.nodeSource (.inl u) = 0 from rfl)).symm
  | inr p => rfl

theorem limitPool_measurable : Measurable fun p : S12.PrimaryInput × Pool => limitPool p.1 p.2 := by
  refine measurable_pi_iff.2 fun a => ?_
  simp only [limitPool_eq]
  have ht : Measurable fun p : S12.PrimaryInput × Pool => p.1 a := (measurable_pi_apply a).comp measurable_fst
  have hs := nodeSource_measurable.comp ht
  exact Measurable.ite (measurableSet_eq_fun hs measurable_const) ((measurable_pi_apply a).comp measurable_snd)
    (hs.prodMk (measurable_pi_iff.2 fun i => measurable_fract.comp (((slotLabel_measurable i).comp ht).sub hs)))

section Assembly
variable (h0 : CriticalFK.P1832.Gap0) (h1 : CriticalFK.P1832.Gap1) (h2 : CriticalFK.P1832.Gap2) (h3 : CriticalFK.P1832.Gap3) (h4 : CriticalFK.P1832.Gap4)
  (h5 : CriticalFK.P1832.Gap5) (h6 : CriticalFK.P1832.Gap6) (h7 : CriticalFK.P1832.Gap7)

/-- Pairs of explorations: Gap5 to Gap7 with `tour_same`. -/
theorem tourRead (h5 : Gap5) (h6 : Gap6) (h7 : Gap7) : Generic TourRead := by
  have hR : Generic fun r r' => Realizes r.1 r.2 ∧ Realizes r'.1 r'.2 := fun Λ q _ _ hq => ⟨{r | Realizes r.1 r.2}, hq.shown, fun _ a _ b => ⟨a, b⟩⟩
  intro Λ q a b c
  obtain ⟨S, hS, h⟩ := ((hR.and h5).and (Generic.and h6 h7)) Λ q a b c
  refine ⟨S, hS, fun r hr r' hr' e e' he => ?_⟩
  obtain ⟨⟨⟨s1, s2⟩, g5⟩, ⟨o, g6⟩, g7⟩ := h r hr r' hr'
  obtain ⟨-, ⟨o', -⟩, -⟩ := h r' hr' r hr
  obtain ⟨e1, eρ⟩ := Prod.mk.inj he
  obtain ⟨es, e2⟩ := Prod.mk.inj e1
  obtain ⟨eh, ep⟩ := Prod.mk.inj e2
  have eh' : r.1.2.1.2 = r'.1.2.1.2 := by have := Real.exp_injective eh; linarith
  obtain ⟨v, sd, rt⟩ := g5 es eh'
  obtain ⟨sz, st⟩ := g6 v
  exact tour_same ⟨s1, s2, rt, sd, sz, st, o, o', fun n n' hn he k => g7 v sd n n' hn he k, ep, eρ⟩

include h0 h1 h2 h3 h4 h5 h6 h7

/-- **Everything which tree and cells show is settled.** -/
theorem settled_plan (κ : SurfaceKind) (Ω : Type) [MeasurableSpace Ω] (x : RawSurfaceData Ω) (hx : IsSurface κ x) (hn : MarksNear x)
    {B : Type} [MeasurableSpace B] {f : Ω → B} {k : S12.PrimaryInput × (S12.Address → ℕ → Bool) → B} (hk : Measurable k)
    (hf : ∀ᵐ ω ∂x.primary.law, f ω = k (treePart (surfaceInput x ω))) : P1831.Settled x f := by
  obtain ⟨hp, hXm⟩ := surface_input hx
  have hX := h0 κ Ω x hx hn
  obtain ⟨q, hq⟩ := hX
  have hX : HasExploration (inputLaw x) := ⟨q, hq⟩
  have := hq.markov
  obtain ⟨E, hE, he⟩ := hXm
  have hpp : IsProbabilityMeasure (pooledLaw x) := by unfold pooledLaw; infer_instance
  have hE1 : Measurable fun p : Ω × Pool => E p.1 := hE.comp measurable_fst
  -- the three views of the big sample
  have v1 : ∀ p : Ω × Pool → Prop, (∀ᵐ a ∂pooledLaw x, p a) → ∀ᵐ w ∂tourLaw x q hE, p w.1 := fun p h => by
    refine ae_of_ae_map measurable_fst.aemeasurable ?_
    change ∀ᵐ a ∂(tourLaw x q hE).fst, p a
    rwa [tourLaw, Measure.fst_compProd]
  have v0 : ∀ p : Ω → Prop, (∀ᵐ a ∂x.primary.law, p a) → ∀ᵐ w ∂tourLaw x q hE, p w.1.1 := fun p h =>
    v1 (fun w => p w.1) (Measure.quasiMeasurePreserving_fst.ae h)
  have v2 : ∀ p : Ω × Data → Prop, (∀ᵐ a ∂x.primary.law ⊗ₘ q.comap E hE, p a) → ∀ᵐ w ∂tourLaw x q hE, p (w.1.1,w.2) := fun p h => by
    refine ae_of_ae_map (f := fun w : (Ω × Pool) × Data => (w.1.1,w.2)) (measurable_fst.fst.prodMk measurable_snd).aemeasurable ?_
    have e : (tourLaw x q hE).map (fun w => (w.1.1,w.2)) = x.primary.law ⊗ₘ q.comap E hE := by
      have := map_draw (pooledLaw x) (g := Prod.fst) measurable_fst (q.comap E hE)
      rw [show (pooledLaw x).map Prod.fst = x.primary.law by rw [pooledLaw, Measure.map_fst_prod]; simp] at this
      exact this
    rwa [e]
  have hE' := v0 _ he
  -- limits
  obtain ⟨l1, m1⟩ := h1 κ Ω x hx hn hX
  have l1' := (l1.pull v0).congr (F' := fun w => limitScene (E w.1.1)) (hE'.mono fun w h => by rw [h])
  have l2' := ((h2 κ Ω x hx hn hX).pull v1).congr (F' := fun w => limitPool (E w.1.1).1 w.1.2) (hE'.mono fun w h => by rw [← h]; rfl)
  have l3' := (h3 κ Ω x hx hn hX q hq E hE he).pull v2
  have lm : ∀ᵐ ω ∂x.primary.law, Tendsto (fun j => pairAreaUnit (x.primary.scale j) * (2 * ((x.primary.finite j ω).1 + 1) : ℝ)) atTop
      (𝓝 (Real.exp (2 * x.height ω))) := by
    have hc : ∀ᵐ ω ∂x.primary.law, x.SpatialComparison ω := by
      cases κ with
      | free => exact hx.1.2.2.2.2.2
      | unit n => exact hx.2.2.2.2.2.2.2.1
    exact hc.mono fun ω h => h.2.2.2.2.2.2.2
  have l4' := ((SubLimit.of_ae lm).pull v0).congr (F' := fun w => Real.exp (2 * (E w.1.1).2.1.2)) (hE'.mono fun w h => by rw [← h]; rfl)
  -- measurable limit
  have eL : (tourLaw x q hE).map (fun w => E w.1.1) = inputLaw x := by
    rw [show (fun w : (Ω × Pool) × Data => E w.1.1) = (fun p : Ω × Pool => E p.1) ∘ Prod.fst from rfl, ← Measure.map_map hE1 measurable_fst]
    change (tourLaw x q hE).fst.map _ = _
    rw [tourLaw, Measure.fst_compProd, show (fun p : Ω × Pool => E p.1) = E ∘ Prod.fst from rfl, ← Measure.map_map hE measurable_fst, pooledLaw,
      Measure.map_fst_prod]
    simp only [measure_univ, one_smul]
    exact (Measure.map_congr he).symm
  have hΦ : Measurable fun w : (Ω × Pool) × Data => (E w.1.1,w.1.2,w.2) :=
    (hE1.comp measurable_fst).prodMk (measurable_fst.snd.prodMk measurable_snd)
  have hL : AEMeasurable (fun a : Input × Pool × Data => limitHistory a.1 a.2.1 a.2.2.2) ((tourLaw x q hE).map fun w => (E w.1.1,w.1.2,w.2)) := by
    have k1 : AEMeasurable (fun a : Input × Pool × Data => limitScene a.1) ((tourLaw x q hE).map fun w => (E w.1.1,w.1.2,w.2)) := by
      refine m1.comp_quasiMeasurePreserving (f := Prod.fst) ⟨measurable_fst, ?_⟩
      rw [Measure.map_map measurable_fst hΦ]
      exact (le_of_eq eL).absolutelyContinuous
    have k2 : Measurable fun a : Input × Pool × Data => limitPool a.1.1 a.2.1 :=
      limitPool_measurable.comp (measurable_fst.fst.prodMk measurable_snd.fst)
    have k3 : Measurable fun a : Input × Pool × Data => Real.exp (2 * a.1.2.1.2) := by fun_prop
    exact (k1.prodMk (k3.prodMk k2).aemeasurable).prodMk measurable_snd.snd.snd.aemeasurable
  exact settled_of_exploration (surface_onSphere hx) hq (tourRead h5 h6 h7) hE he (h4 κ Ω x hx) hL
    ((l1'.prod (l4'.prod l2')).prod l3') hk hf

/-- What the step at a shows, read from tree and cells. -/
def stepOf (a : S12.Address) (s : Bool) (t : S12.PrimaryInput × (S12.Address → ℕ → Bool)) :
    Unit ⊕ ((Unit ⊕ S12.PrimaryNode) × (ℕ → ℕ → Bool)) :=
  if decide (I01.nodeSource (t.1 a) ≠ 0) = s then .inr (t.1 a,fun k => t.2 (childAddress a k)) else .inl ()

omit h0 h1 h2 h3 h4 h5 h6 h7 in
theorem stepOf_measurable (a : S12.Address) (s : Bool) : Measurable (stepOf a s) := by
  have ht : Measurable fun t : S12.PrimaryInput × (S12.Address → ℕ → Bool) => t.1 a := (measurable_pi_apply a).comp measurable_fst
  have hs := nodeSource_measurable.comp ht
  have hz : MeasurableSet {t : S12.PrimaryInput × (S12.Address → ℕ → Bool) | I01.nodeSource (t.1 a) = 0} := measurableSet_eq_fun hs measurable_const
  refine Measurable.ite ?_ (measurable_inr.comp (ht.prodMk (measurable_pi_iff.2 fun k => (measurable_pi_apply _).comp measurable_snd))) measurable_const
  cases s
  · convert hz using 1; ext t; simp
  · convert hz.compl using 1; ext t; simp

variable (h8 : CriticalFK.P1832.Gap8)
include h8

omit h1 h2 h3 h4 h5 h6 h7 in
/-- The places of the limit cells. -/
theorem cells_plan (κ : SurfaceKind) (Ω : Type) [MeasurableSpace Ω] (x : RawSurfaceData Ω) (hx : IsSurface κ x) (hn : MarksNear x) :
    ∀ᵐ ω ∂x.primary.law, ∀ a, cellRead x a ω = (treePart (surfaceInput x ω)).2 a := by
  filter_upwards [h8 κ Ω x hx hn (h0 κ Ω x hx hn)] with ω h a
  funext i
  unfold cellRead
  rw [h a]; rfl

theorem step_plan (κ : SurfaceKind) (Ω : Type) [MeasurableSpace Ω] (x : RawSurfaceData Ω) (hx : IsSurface κ x) (hn : MarksNear x)
    (a : S12.Address) (s : Bool) : P1831.Settled x (step x a s) := by
  refine settled_plan h0 h1 h2 h3 h4 h5 h6 h7 κ Ω x hx hn (stepOf_measurable a s) ?_
  filter_upwards [cells_plan h0 h8 κ Ω x hx hn] with ω h
  unfold step stepOf
  simp only [h]
  rfl

theorem Gap7_plan : CriticalFK.P1831.Gap7' := fun _ _ κ Ω _ x hx hn a _ => step_plan h0 h1 h2 h3 h4 h5 h6 h7 h8 κ Ω x hx hn a false

theorem Gap6_plan : CriticalFK.P1831.Gap6' := fun _ _ κ Ω _ x hx hn =>
  have hc (a : S12.Address) : P1831.Settled x (cellRead x a) :=
    settled_plan h0 h1 h2 h3 h4 h5 h6 h7 κ Ω x hx hn (k := fun t => t.2 a) ((measurable_pi_apply a).comp measurable_snd)
      ((cells_plan h0 h8 κ Ω x hx hn).mono fun _ h => h a)
  ⟨hc [], hc [0], fun a _ => step_plan h0 h1 h2 h3 h4 h5 h6 h7 h8 κ Ω x hx hn a true⟩

end Assembly

end CriticalFK.P1832
