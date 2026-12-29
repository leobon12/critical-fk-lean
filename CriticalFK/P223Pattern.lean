import CriticalFK.P223Sweep
import CriticalFK.P223Standard

/-! The restricted pattern of a random caller is a measurable function of the
sample as soon as its node is a `GoodNode`. -/
noncomputable section
open MeasureTheory Set Filter Topology
open IGBlueprint hiding Wall
open scoped ENNReal Classical
namespace CriticalFK.P223
open S10 S11

variable {Ω : Type} [MeasurableSpace Ω]

theorem measurable_mem_layer (z : ℂ) : MeasurableSet {A : Layer | z ∈ A.trace} := by
  have h := P202.measurable_layer_hit_closedBall z 0
  simpa only [Metric.closedBall_zero, singleton_inter_nonempty] using h

theorem measurable_layerMean_at {D : Ω → Window} {A : Ω → Layer} (hD : Measurable D)
    (hA : Measurable A) (z : ℂ) : Measurable fun ω => layerMean (D ω) (A ω) z := by
  have hp : Measurable fun ω => ((D ω, A ω), z) := (hD.prodMk hA).prodMk measurable_const
  have he : (fun ω => layerMean (D ω) (A ω) z) =
      (fun p : (Window × Layer) × ℂ => layerMean p.1.1 p.1.2 p.2) ∘ (fun ω => ((D ω, A ω), z)) :=
    funext fun _ => rfl
  rw [he]
  exact P202.measurable_layerMean.comp hp

theorem measurable_cell_at {D : Ω → Window} {A : Ω → Layer} (hD : Measurable D)
    (hA : Measurable A) (n : ℕ) : Measurable fun ω => cell (D ω) (A ω) n := by
  have hp : Measurable fun ω => (D ω, A ω) := hD.prodMk hA
  have he : (fun ω => cell (D ω) (A ω) n) =
      (fun p : Window × Layer => cell p.1 p.2 n) ∘ (fun ω => (D ω, A ω)) := funext fun _ => rfl
  rw [he]
  exact (P202.measurable_cell n).comp hp

theorem measurable_cellIndexAt {D : Ω → Window} {A : Ω → Layer} (hD : Measurable D)
    (hA : Measurable A) (z : ℂ) : Measurable fun ω => cellIndexAt (D ω) (A ω) z := by
  have hm (n : ℕ) : MeasurableSet {ω | z ∈ points (cell (D ω) (A ω) n)} :=
    (measurable_cell_at hD hA n) (measurable_mem_window z)
  generalize hE : (fun n ω => z ∈ points (cell (D ω) (A ω) n)) = E at hm
  have hE' (n ω) : (z ∈ points (cell (D ω) (A ω) n)) = E n ω := congrFun (congrFun hE n) ω
  have hc (ω) : cellIndexAt (D ω) (A ω) z = if h : ∃ n, E n ω then Nat.find h else 0 := by
    unfold cellIndexAt
    simp only [hE']
  simp only [hc]
  replace hm (n : ℕ) : MeasurableSet {ω | E n ω} := by simpa only [← hE] using hm n
  refine measurable_to_countable' fun j => ?_
  have he : (fun ω => if h : ∃ n, E n ω then Nat.find h else 0) ⁻¹' {j} =
      ({ω | E j ω} ∩ ⋂ i : Fin j, {ω | E i ω}ᶜ) ∪ ({_ω | j = 0} ∩ ⋂ n, {ω | E n ω}ᶜ) := by
    ext ω
    simp only [mem_preimage, mem_singleton_iff, mem_union, mem_inter_iff, mem_ofPred_eq,
      mem_iInter, mem_compl_iff]
    split_ifs with h
    · rw [Nat.find_eq_iff]
      constructor
      · rintro ⟨h1, h2⟩; exact Or.inl ⟨h1, fun i => h2 i i.2⟩
      · rintro (⟨h1, h2⟩ | ⟨_, h2⟩)
        · exact ⟨h1, fun i hi => h2 ⟨i, hi⟩⟩
        · exact absurd h fun ⟨n, hn⟩ => h2 n hn
    · constructor
      · intro h1; exact Or.inr ⟨h1.symm, fun n hn => h ⟨n, hn⟩⟩
      · rintro (⟨h1, _⟩ | ⟨h1, _⟩)
        · exact absurd ⟨j, h1⟩ h
        · exact h1.symm
  rw [he]
  exact ((hm j).inter (MeasurableSet.iInter fun i : Fin j => (hm i).compl)).union
    ((MeasurableSet.const _).inter (MeasurableSet.iInter fun n => (hm n).compl))

theorem stageMean_zero (C : UnroutedCaller) (z : ℂ) : stageMean C 0 z =
    layerMean C.node.domain (nodeLayer C.node) z - C.node.mean * heightGap := by
  simp [stageMean, nodeLayer]

theorem stageMean_one (C : UnroutedCaller) (z : ℂ) : stageMean C 1 z =
    layerMean (nextHalf 0 C.node (cellIndexAt C.node.domain (nodeLayer C.node) z)).domain
      (nodeLayer (nextHalf 0 C.node (cellIndexAt C.node.domain (nodeLayer C.node) z))) z -
        C.node.mean * heightGap := by
  simp [stageMean, nodeLayer, nextHalf]

def traceLayer (C : UnroutedCaller) (k : Fin 2) : Layer :=
  ⟨⟨stageTrace C k, by unfold stageTrace drawnHalfLayers; exact isClosed_closure⟩, fun _ => 0⟩

section
variable {h : Ω → PlaneField} {C : Ω → UnroutedCaller}

theorem measurable_stageMean (hs : CallerFamilyMeasurable) (hh : Measurable h)
    (hN : GoodNode h fun ω => (C ω).node) (k : Fin 2) (z : ℂ) :
    Measurable fun ω => stageMean (C ω) k z := by
  have hm : Measurable fun ω => (C ω).node.mean * heightGap := hN.2.1.mul_const _
  fin_cases k
  · simp only [Fin.zero_eta, stageMean_zero]
    exact (measurable_layerMean_at hN.1 (hN.layer hs hh) z).sub hm
  · simp only [Fin.mk_one, stageMean_one]
    refine Measurable.sub ?_ hm
    have hj (j : ℕ) := hN.next hs hh (c := fun _ => 0) measurable_const j
    exact IGBlueprint.Lib.N42_1Fin.measurable_cases
      (measurable_cellIndexAt hN.1 (hN.layer hs hh) z)
      (fun j => measurable_layerMean_at (hj j).1 ((hj j).layer hs hh) z)

theorem measurable_traceLayer (hs : CallerFamilyMeasurable) (hh : Measurable h)
    (hN : GoodNode h fun ω => (C ω).node) (k : Fin 2) :
    Measurable fun ω => traceLayer (C ω) k :=
  measurable_layer_of (hN.drawn hs hh (k.val + 1)) measurable_const

theorem measurable_rim (hN : GoodNode h fun ω => (C ω).node) (V : Window) :
    Measurable fun ω => (restrictCaller (C ω) V []).rim := by
  refine measurable_layer_of (fun O hO => ?_) measurable_const
  have : {ω | ((restrictCaller (C ω) V []).rim.trace ∩ O).Nonempty} =
      (fun ω => (C ω).node.domain) ⁻¹' {W | (frontier (points W) ∩ (points V ∩ O)).Nonempty} := by
    ext ω
    change (closure (frontier (points (C ω).node.domain) ∩ points V) ∩ O).Nonempty ↔ _
    rw [closure_inter_open_nonempty_iff hO, inter_assoc]; rfl
  rw [this]
  exact hN.1 (measurable_frontier_hit (V.isOpen.inter hO))

theorem measurable_localLayer (hs : CallerFamilyMeasurable) (hh : Measurable h)
    (hN : GoodNode h fun ω => (C ω).node) (V : Window) (k : Fin 2) :
    Measurable fun ω => localLayer (C ω) V k := by
  refine measurable_layer_of (fun O hO => ?_) (measurable_pi_iff.2 fun n => ?_)
  · have : {ω | ((localLayer (C ω) V k).trace ∩ O).Nonempty} =
        {ω | (stageTrace (C ω) k ∩ (points V ∩ O)).Nonempty} := by
      ext ω
      change (closure (stageTrace (C ω) k ∩ points V) ∩ O).Nonempty ↔ _
      rw [closure_inter_open_nonempty_iff hO, inter_assoc]; rfl
    rw [this]
    exact hN.drawn hs hh (k.val + 1) _ (V.isOpen.inter hO)
  · refine Measurable.ite ?_ (measurable_stageMean hs hh hN k _) measurable_const
    exact ((MeasurableSet.const (rationalPoint n ∈ points V)).inter
      (hN.1 (measurable_mem_window (rationalPoint n)))).inter
        ((measurable_traceLayer hs hh hN k) (measurable_mem_layer (rationalPoint n))).compl

theorem measurable_grouping (hs : CallerFamilyMeasurable) (hh : Measurable h)
    (hN : GoodNode h fun ω => (C ω).node) (V : Window) :
    Measurable fun ω => componentGrouping (C ω) V := by
  refine measurable_pi_iff.2 fun k => measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun j => ?_
  have hT := measurable_traceLayer hs hh hN k
  have hn (z : ℂ) : MeasurableSet {ω | z ∈ points V \ stageTrace (C ω) k} :=
    (MeasurableSet.const (z ∈ points V)).inter (hT (measurable_mem_layer z)).compl
  have hc : MeasurableSet {ω | rationalPoint j ∈ connectedComponentIn
      (points (C ω).node.domain \ stageTrace (C ω) k) (rationalPoint i)} := by
    have h1 : Measurable fun ω => MoT.S05M2.cpt (P202.offL (C ω).node.domain (traceLayer (C ω) k))
        (rationalPoint i) :=
      MoT.S05M2.measurable_cpt.comp ((P202.measurable_offL.comp (hN.1.prodMk hT)).prodMk
        measurable_const)
    have h2 := h1 (measurable_mem_window (rationalPoint j))
    convert h2 using 1
    ext ω
    change _ ↔ rationalPoint j ∈ connectedComponentIn
      (points (P202.offL (C ω).node.domain (traceLayer (C ω) k))) (rationalPoint i)
    rw [P202.points_offL]; rfl
  exact measurable_decide_of ((hn _).inter ((hn _).inter hc))

theorem measurable_geoPattern (hs : CallerFamilyMeasurable) (hh : Measurable h)
    (hN : GoodNode h fun ω => (C ω).node) (hside : Measurable fun ω => (C ω).interiorSide)
    (hkind : Measurable fun ω => (C ω).kind) (V : Window) :
    Measurable fun ω => restrictCaller (C ω) V [] := by
  have hD : Measurable fun ω => (restrictCaller (C ω) V []).domain := by
    have he : (fun ω => (restrictCaller (C ω) V []).domain) =
        fun ω => (C ω).node.domain ⊓ V := by
      funext ω
      exact TopologicalSpace.Opens.ext (((C ω).node.domain.isOpen.inter V.isOpen).interior_eq)
    rw [he]
    exact Lib.N2_3.measurable_inf_window.comp (hN.1.prodMk measurable_const)
  exact measurable_comap_iff.2 (hD.prodMk ((measurable_rim hN V).prodMk
    ((measurable_pi_iff.2 fun k => measurable_localLayer hs hh hN V k).prodMk
      ((measurable_grouping hs hh hN V).prodMk (hside.prodMk (hkind.prodMk measurable_const))))))

/-- The caller performs a local operation in B. -/
def UsedIn (C : UnroutedCaller) (B : Set ℂ) : Prop :=
  ((frontier (points C.node.domain) ∪ stageTrace C 0 ∪ stageTrace C 1) ∩ B).Nonempty ∧
    (points C.node.domain ∩ B).Nonempty

theorem measurable_usedIn (hs : CallerFamilyMeasurable) (hh : Measurable h)
    (hN : GoodNode h fun ω => (C ω).node) (B : Window) :
    MeasurableSet {ω | UsedIn (C ω) (points B)} := by
  have h1 := hN.1 (measurable_frontier_hit B.isOpen)
  have h2 (k : Fin 2) : MeasurableSet {ω | (stageTrace (C ω) k ∩ points B).Nonempty} :=
    hN.drawn hs hh (k.val + 1) _ B.isOpen
  have he : {ω | UsedIn (C ω) (points B)} =
      (((fun ω => (C ω).node.domain) ⁻¹' {W | (frontier (points W) ∩ points B).Nonempty} ∪
        {ω | (stageTrace (C ω) 0 ∩ points B).Nonempty}) ∪
        {ω | (stageTrace (C ω) 1 ∩ points B).Nonempty}) ∩
      (fun ω => (C ω).node.domain) ⁻¹' {W | (points W ∩ points B).Nonempty} := by
    ext ω
    have h3 (P Q R S : Set ℂ) : ((P ∪ Q ∪ R) ∩ S).Nonempty ↔
        ((P ∩ S).Nonempty ∨ (Q ∩ S).Nonempty) ∨ (R ∩ S).Nonempty := by
      rw [union_inter_distrib_right, union_inter_distrib_right, union_nonempty, union_nonempty]
    exact and_congr (h3 _ _ _ _) Iff.rfl
  rw [he]
  exact ((h1.union (h2 0)).union (h2 1)).inter (hN.1 (measurable_window_hit B.isOpen))

end

theorem measurable_closure_sub (U : Window) :
    MeasurableSet {W : Window | closure (points W) ⊆ points U} := by
  by_cases hU : (points U)ᶜ.Nonempty
  swap
  · have : {W : Window | closure (points W) ⊆ points U} = univ := by
      rw [eq_univ_iff_forall]
      intro W x _
      by_contra hx
      exact hU ⟨x, hx⟩
    rw [this]; exact MeasurableSet.univ
  have he : {W : Window | closure (points W) ⊆ points U}ᶜ =
      ⋃ m : ℕ, ⋂ n : ℕ, ⋃ q : ℚ × ℚ, {W | MoT.S05M2.rpt q ∈ points W ∧
        ‖MoT.S05M2.rpt q‖ ≤ m ∧ Metric.infDist (MoT.S05M2.rpt q) (points U)ᶜ < 1 / ((n : ℝ) + 1)} := by
    ext W
    simp only [mem_compl_iff, mem_ofPred_eq, mem_iUnion, mem_iInter, not_subset]
    constructor
    · rintro ⟨x, hx, hxU⟩
      obtain ⟨m, hm⟩ := exists_nat_gt (‖x‖ + 1)
      refine ⟨m, fun n => ?_⟩
      have hn : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      have hn1 : 1 / ((n : ℝ) + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
      obtain ⟨y, hy, hyW⟩ := mem_closure_iff.1 hx _ Metric.isOpen_ball (Metric.mem_ball_self hn)
      obtain ⟨q, hqW, hq⟩ := dense_rpt.exists_mem_open (W.isOpen.inter Metric.isOpen_ball) ⟨y, hyW, hy⟩
      have hd : dist (MoT.S05M2.rpt q) x < 1 / ((n : ℝ) + 1) := hq
      refine ⟨q, hqW, ?_, (Metric.infDist_le_dist_of_mem hxU).trans_lt hd⟩
      have := norm_le_norm_add_norm_sub' (MoT.S05M2.rpt q) x
      rw [← dist_eq_norm] at this
      linarith
    · rintro ⟨m, hm⟩
      choose q hqW hqm hq using hm
      obtain ⟨x, _, φ, hφ, hx⟩ := (isCompact_closedBall (0 : ℂ) m).tendsto_subseq
        (x := fun n => MoT.S05M2.rpt (q n)) (fun n => mem_closedBall_zero_iff.2 (hqm n))
      refine ⟨x, mem_closure_of_tendsto hx (Eventually.of_forall fun n => hqW _), fun hxU => ?_⟩
      have h0 : Metric.infDist x (points U)ᶜ = 0 := by
        refine le_antisymm (le_of_tendsto_of_tendsto'
          (((Metric.continuous_infDist_pt _).tendsto x).comp hx)
          (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop) fun n => ?_)
          Metric.infDist_nonneg
        exact (hq (φ n)).le
      exact (U.isOpen.isClosed_compl.mem_iff_infDist_zero hU).2 h0 hxU
  rw [← MeasurableSet.compl_iff, he]
  exact MeasurableSet.iUnion fun m => MeasurableSet.iInter fun n => MeasurableSet.iUnion fun q =>
    (measurable_mem_window _).inter (MeasurableSet.const _)

end CriticalFK.P223
