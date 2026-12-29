import CriticalFK.P214Sweep
import CriticalFK.P202Measurable
import MoT.S03S2A
import CriticalFK.S11DefsCallers

/-! The half-layer sweep from a random domain, a random mean and a random field
of the plane: domains, means, flags, layers and closed traces are measurable. -/
noncomputable section
open MeasureTheory Set Filter Topology
open IGBlueprint hiding Wall
open scoped ENNReal Classical
namespace CriticalFK.P223
open S10

variable {Ω : Type} [MeasurableSpace Ω]

/-- The second clause of `S10.TwoValuedFamilySpec`. -/
def CallerFamilyMeasurable : Prop :=
  ∀ V : Window, Measurable (fun x : Window × ℝ × ℝ × ℝ × Fld V =>
    if x.1 ≤ V then
      twoValuedFamily x.1 x.2.1 x.2.2.1 x.2.2.2.1 (restrictField x.1 x.2.2.2.2)
    else emptyLayer)

theorem dense_rpt : DenseRange MoT.S05M2.rpt := by
  have h : DenseRange (Prod.map ((↑) : ℚ → ℝ) ((↑) : ℚ → ℝ)) :=
    Rat.denseRange_cast.prodMap Rat.denseRange_cast
  exact Complex.equivRealProdCLM.symm.surjective.denseRange.comp h
    Complex.equivRealProdCLM.symm.continuous

/-- The data of a random node are measurable and its field is read from h. -/
def GoodNode (h : Ω → PlaneField) (N : Ω → HalfNode) : Prop :=
  Measurable (fun ω => (N ω).domain) ∧ Measurable (fun ω => (N ω).mean) ∧
  Measurable (fun ω => (N ω).present) ∧ Measurable (fun ω => (N ω).active) ∧
  ∀ ω, (N ω).field = restrictField (N ω).domain (h ω)

def nodeLayer (N : HalfNode) : Layer := halfLayer N.domain N.mean N.field

theorem GoodNode.layer (hs : CallerFamilyMeasurable) {h : Ω → PlaneField}
    (hh : Measurable h) {N : Ω → HalfNode} (hN : GoodNode h N) :
    Measurable fun ω => nodeLayer (N ω) := by
  obtain ⟨hD, hm, _, _, hf⟩ := hN
  have hp : Measurable fun ω =>
      ((N ω).domain, (N ω).mean * heightGap, heightGap, heightGap, h ω) :=
    hD.prodMk ((hm.mul_const heightGap).prodMk (measurable_const.prodMk
      (measurable_const.prodMk hh)))
  have := (hs ⊤).comp hp
  simpa only [Function.comp_def, le_top, ite_true, nodeLayer, hf, halfLayer, twoValued] using this

theorem goodNode_root {h : Ω → PlaneField} {D : Ω → Window} {c : Ω → ℝ}
    (hD : Measurable D) (hc : Measurable c) :
    GoodNode h (fun ω => rootNode (D ω) (c ω) (restrictField (D ω) (h ω))) :=
  ⟨hD, hc, measurable_const, measurable_const, fun _ => rfl⟩

theorem GoodNode.reroot {h : Ω → PlaneField} {N : Ω → HalfNode} (hN : GoodNode h N) :
    GoodNode h (fun ω => rootNode (N ω).domain (N ω).mean (N ω).field) :=
  ⟨hN.1, hN.2.1, measurable_const, measurable_const, hN.2.2.2.2⟩

theorem nextHalf_domain (c : ℝ) (N : HalfNode) (i : ℕ) :
    (nextHalf c N i).domain = cell N.domain (nodeLayer N) i := rfl
theorem nextHalf_mean (c : ℝ) (N : HalfNode) (i : ℕ) :
    (nextHalf c N i).mean = (nodeLayer N).label i / heightGap := rfl
theorem nextHalf_present (c : ℝ) (N : HalfNode) (i : ℕ) :
    (nextHalf c N i).present = decide (N.present = true ∧ N.active = true ∧
      CellIndex N.domain (nodeLayer N) i) :=
  Bool.eq_iff_iff.2 (by simp only [nextHalf, nodeLayer, decide_eq_true_eq]; exact decide_eq_true_iff.symm)
theorem nextHalf_active (c : ℝ) (N : HalfNode) (i : ℕ) :
    (nextHalf c N i).active = decide ((N.present = true ∧ N.active = true ∧
      CellIndex N.domain (nodeLayer N) i) ∧ (nodeLayer N).label i / heightGap ≠ c - 2 ∧
        (nodeLayer N).label i / heightGap ≠ c + 2) :=
  Bool.eq_iff_iff.2 (by simp only [nextHalf, nodeLayer, decide_eq_true_eq]; exact decide_eq_true_iff.symm)
theorem nextHalf_field (c : ℝ) (N : HalfNode) (i : ℕ) (h : PlaneField)
    (hf : N.field = restrictField N.domain h) :
    (nextHalf c N i).field = restrictField (nextHalf c N i).domain h := by
  have he : (nextHalf c N i).field = restrictField (nextHalf c N i).domain N.field := rfl
  rw [he, hf]
  exact MoT.S03S2.rest_rest (P202.cell_le' _ _ _) le_top _

theorem measurable_decide_of {p : Ω → Prop} [∀ ω, Decidable (p ω)] (h : MeasurableSet {ω | p ω}) :
    Measurable fun ω => decide (p ω) := by
  apply measurable_to_bool
  simpa only [preimage, mem_singleton_iff, decide_eq_true_eq] using h

theorem measurable_nodeCell {N : Ω → HalfNode}
    (hpair : Measurable fun ω => ((N ω).domain, nodeLayer (N ω))) (i : ℕ) :
    Measurable (fun ω => cell (N ω).domain (nodeLayer (N ω)) i) ∧
    MeasurableSet {ω | CellIndex (N ω).domain (nodeLayer (N ω)) i} := by
  generalize hf : (fun ω => ((N ω).domain, nodeLayer (N ω))) = f at hpair
  have h1 : (fun ω => cell (N ω).domain (nodeLayer (N ω)) i) =
      (fun p : Window × Layer => cell p.1 p.2 i) ∘ f := by rw [← hf]; rfl
  have h2 : {ω | CellIndex (N ω).domain (nodeLayer (N ω)) i} =
      f ⁻¹' {p : Window × Layer | CellIndex p.1 p.2 i} := by rw [← hf]; rfl
  rw [h1, h2]
  exact ⟨(P202.measurable_cell i).comp hpair, hpair (P202.measurableSet_cellIndex i)⟩

theorem GoodNode.next (hs : CallerFamilyMeasurable) {h : Ω → PlaneField}
    (hh : Measurable h) {N : Ω → HalfNode} (hN : GoodNode h N) {c : Ω → ℝ}
    (hc : Measurable c) (i : ℕ) : GoodNode h (fun ω => nextHalf (c ω) (N ω) i) := by
  have hL := hN.layer hs hh
  obtain ⟨hD, _, hP, hA, hf⟩ := hN
  have hpair : Measurable fun ω => ((N ω).domain, nodeLayer (N ω)) := hD.prodMk hL
  have hm : Measurable fun ω => (nodeLayer (N ω)).label i / heightGap :=
    ((P202.measurable_label_apply i).comp hL).div_const _
  have e1 : MeasurableSet {ω | (N ω).present = true} := measurableSet_eq_fun hP measurable_const
  have e2 : MeasurableSet {ω | (N ω).active = true} := measurableSet_eq_fun hA measurable_const
  have e3 : MeasurableSet {ω | CellIndex (N ω).domain (nodeLayer (N ω)) i} :=
    (measurable_nodeCell hpair i).2
  have e4 : MeasurableSet {ω | (nodeLayer (N ω)).label i / heightGap ≠ c ω - 2} :=
    (measurableSet_eq_fun hm (hc.sub_const 2)).compl
  have e5 : MeasurableSet {ω | (nodeLayer (N ω)).label i / heightGap ≠ c ω + 2} :=
    (measurableSet_eq_fun hm (hc.add_const 2)).compl
  have hp : MeasurableSet {ω | (N ω).present = true ∧ (N ω).active = true ∧
      CellIndex (N ω).domain (nodeLayer (N ω)) i} := by
    rw [ofPred_and, ofPred_and]; exact e1.inter (e2.inter e3)
  have h1 : Measurable fun ω => (nextHalf (c ω) (N ω) i).domain := by
    simp only [nextHalf_domain]
    exact (measurable_nodeCell hpair i).1
  have h2 : Measurable fun ω => (nextHalf (c ω) (N ω) i).mean := by
    simp only [nextHalf_mean]; exact hm
  have h3 : Measurable fun ω => (nextHalf (c ω) (N ω) i).present := by
    simp only [nextHalf_present]; exact measurable_decide_of hp
  have h4 : Measurable fun ω => (nextHalf (c ω) (N ω) i).active := by
    simp only [nextHalf_active]
    refine measurable_decide_of ?_
    rw [ofPred_and, ofPred_and (p := fun ω => (nodeLayer (N ω)).label i / heightGap ≠ c ω - 2)]
    exact hp.inter (e4.inter e5)
  exact ⟨h1, h2, h3, h4, fun ω => nextHalf_field _ _ _ _ (hf ω)⟩

theorem GoodNode.sweep (hs : CallerFamilyMeasurable) {h : Ω → PlaneField}
    (hh : Measurable h) {N : Ω → HalfNode} (hN : GoodNode h N) (a : List ℕ) :
    GoodNode h (fun ω => sweepNode (N ω).domain (N ω).mean (N ω).field a) := by
  induction a using List.reverseRecOn with
  | nil => exact hN.reroot
  | append_singleton a i ih =>
    simpa only [P214.sweepNode_append_singleton] using ih.next hs hh hN.2.1 i

/-- Hitting events of a random set for all open sets. -/
def HitMeasurable (T : Ω → Set ℂ) : Prop :=
  ∀ O : Set ℂ, IsOpen O → MeasurableSet {ω | (T ω ∩ O).Nonempty}

theorem measurable_mem_window (z : ℂ) : MeasurableSet {W : Window | z ∈ points W} :=
  (measurable_id.prodMk measurable_const) MoT.S05M2.meas_mem

theorem measurable_ball_sub (c : ℂ) (r : ℝ) :
    MeasurableSet {W : Window | Metric.closedBall c r ⊆ points W} :=
  MoT.S05M2.meas_ball measurable_id c r

theorem exists_rpt_ball {O : Set ℂ} (hO : IsOpen O) {x : ℂ} (hx : x ∈ O) :
    ∃ (q : ℚ × ℚ) (r : ℚ), 0 < r ∧ x ∈ Metric.ball (MoT.S05M2.rpt q) (r : ℝ) ∧
      Metric.closedBall (MoT.S05M2.rpt q) (r : ℝ) ⊆ O := by
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hO x hx
  obtain ⟨r, hr0, hr⟩ := exists_rat_btwn (show (0 : ℝ) < ε / 2 by positivity)
  obtain ⟨q, hq⟩ := dense_rpt.exists_dist_lt x (show (0 : ℝ) < r by exact_mod_cast hr0)
  refine ⟨q, r, by exact_mod_cast hr0, hq, fun y hy => hb ?_⟩
  have h1 := Metric.mem_closedBall.1 hy
  rw [Metric.mem_ball]
  calc dist y x ≤ dist y (MoT.S05M2.rpt q) + dist (MoT.S05M2.rpt q) x := dist_triangle _ _ _
    _ < ε := by rw [dist_comm (MoT.S05M2.rpt q) x]; linarith

theorem measurable_window_hit {O : Set ℂ} (hO : IsOpen O) :
    MeasurableSet {W : Window | (points W ∩ O).Nonempty} := by
  have he : {W : Window | (points W ∩ O).Nonempty} =
      ⋃ q : ℚ × ℚ, {W : Window | MoT.S05M2.rpt q ∈ points W ∧ MoT.S05M2.rpt q ∈ O} := by
    ext W
    simp only [mem_ofPred_eq, mem_iUnion]
    constructor
    · intro h
      obtain ⟨q, hq⟩ := dense_rpt.exists_mem_open (W.isOpen.inter hO) h
      exact ⟨q, hq⟩
    · rintro ⟨q, hq⟩; exact ⟨_, hq⟩
  rw [he]
  exact MeasurableSet.iUnion fun q => (measurable_mem_window _).inter (MeasurableSet.const _)

theorem ball_frontier {s t : Set ℂ} (hs : IsPreconnected s) (h1 : (s ∩ t).Nonempty)
    (h2 : (s ∩ tᶜ).Nonempty) : (s ∩ frontier t).Nonempty := by
  by_contra hne
  have hd (x) (hx : x ∈ s) : x ∉ frontier t := fun h => hne ⟨x, hx, h⟩
  obtain ⟨x, hx, hx1, hx2⟩ := hs (interior t) (closure t)ᶜ isOpen_interior
    isClosed_closure.isOpen_compl (fun x hx => by
      by_cases h : x ∈ closure t
      · exact Or.inl (by_contra fun hi => hd x hx ⟨h, hi⟩)
      · exact Or.inr h)
    (h1.imp fun x hx => ⟨hx.1, by_contra fun hi => hd x hx.1 ⟨subset_closure hx.2, hi⟩⟩)
    (h2.imp fun x hx => ⟨hx.1, fun hc => hd x hx.1 ⟨hc, fun hi => hx.2 (interior_subset hi)⟩⟩)
  exact hx2 (subset_closure (interior_subset hx1))

theorem measurable_frontier_hit {O : Set ℂ} (hO : IsOpen O) :
    MeasurableSet {W : Window | (frontier (points W) ∩ O).Nonempty} := by
  have he : {W : Window | (frontier (points W) ∩ O).Nonempty} =
      ⋃ q : ℚ × ℚ, ⋃ r : ℚ, {W : Window |
        (0 < r ∧ Metric.closedBall (MoT.S05M2.rpt q) (r : ℝ) ⊆ O) ∧
        ¬ Metric.closedBall (MoT.S05M2.rpt q) (r : ℝ) ⊆ points W ∧
        (points W ∩ Metric.ball (MoT.S05M2.rpt q) (r : ℝ)).Nonempty} := by
    ext W
    simp only [mem_ofPred_eq, mem_iUnion]
    constructor
    · rintro ⟨x, hx, hxO⟩
      obtain ⟨q, r, hr, hxb, hb⟩ := exists_rpt_ball hO hxO
      refine ⟨q, r, ⟨hr, hb⟩, fun hs => ?_, ?_⟩
      · have : x ∈ interior (points W) := by
          rw [show interior (points W) = points W from W.isOpen.interior_eq]; exact hs (Metric.ball_subset_closedBall hxb)
        exact hx.2 this
      · obtain ⟨y, hy, hyW⟩ := mem_closure_iff.1 hx.1 _ Metric.isOpen_ball hxb
        exact ⟨y, hyW, hy⟩
    · rintro ⟨q, r, ⟨hr, hb⟩, hn, y, hyW, hyb⟩
      obtain ⟨z, hz, hzW⟩ := not_subset.1 hn
      obtain ⟨x, hx, hxf⟩ := ball_frontier (convex_closedBall (MoT.S05M2.rpt q) (r : ℝ)).isPreconnected
        ⟨y, Metric.ball_subset_closedBall hyb, hyW⟩ ⟨z, hz, hzW⟩
      exact ⟨x, hxf, hb hx⟩
  rw [he]
  exact MeasurableSet.iUnion fun q => MeasurableSet.iUnion fun r => (MeasurableSet.const _).inter
    ((measurable_ball_sub _ _).compl.inter (measurable_window_hit Metric.isOpen_ball))

theorem GoodNode.drawn (hs : CallerFamilyMeasurable) {h : Ω → PlaneField}
    (hh : Measurable h) {N : Ω → HalfNode} (hN : GoodNode h N) (n : ℕ) :
    HitMeasurable (fun ω => drawnHalfLayers (N ω).domain (N ω).mean (N ω).field n) := by
  intro O hO
  have he : {ω | (drawnHalfLayers (N ω).domain (N ω).mean (N ω).field n ∩ O).Nonempty} =
      {ω | (frontier (points (N ω).domain) ∩ O).Nonempty} ∪ ⋃ a : List ℕ,
        {ω | a.length < n ∧
          ((sweepNode (N ω).domain (N ω).mean (N ω).field a).present = true ∧
           (sweepNode (N ω).domain (N ω).mean (N ω).field a).active = true) ∧
          ((nodeLayer (sweepNode (N ω).domain (N ω).mean (N ω).field a)).trace ∩ O).Nonempty} := by
    ext ω
    simp only [drawnHalfLayers, mem_ofPred_eq, closure_inter_open_nonempty_iff hO, mem_union,
      mem_iUnion, union_inter_distrib_right, union_nonempty, nodeLayer]
    refine or_congr Iff.rfl ?_
    constructor
    · rintro ⟨x, hx, hxO⟩
      simp only [mem_iUnion, exists_prop] at hx
      obtain ⟨a, ha, hp, hxa⟩ := hx
      exact ⟨a, ha, hp, x, hxa, hxO⟩
    · rintro ⟨a, ha, hp, x, hxa, hxO⟩
      exact ⟨x, by simp only [mem_iUnion, exists_prop]; exact ⟨a, ha, hp, hxa⟩, hxO⟩
  rw [he]
  refine (hN.1 (measurable_frontier_hit hO)).union (MeasurableSet.iUnion fun a => ?_)
  have ha := hN.sweep hs hh a
  exact (MeasurableSet.const _).inter (((measurableSet_eq_fun ha.2.2.1 measurable_const).inter
    (measurableSet_eq_fun ha.2.2.2.1 measurable_const)).inter
      ((ha.layer hs hh) (P202.measurable_layer_hit hO)))

theorem measurable_layer_of {A : Ω → Layer} (ht : HitMeasurable fun ω => (A ω).trace)
    (hl : Measurable fun ω => (A ω).label) : Measurable A := by
  rw [measurable_iff_comap_le]
  change MeasurableSpace.comap A (MeasurableSpace.comap Layer.trace planeHitting ⊔
    MeasurableSpace.comap Layer.label inferInstance) ≤ _
  rw [MeasurableSpace.comap_sup, MeasurableSpace.comap_comp, MeasurableSpace.comap_comp]
  refine sup_le ?_ (measurable_iff_comap_le.1 hl)
  rw [← measurable_iff_comap_le]
  refine @measurable_generateFrom _ _ _ _ _ ?_
  rintro _ ⟨O, hO, rfl⟩
  exact ht O hO

end CriticalFK.P223
