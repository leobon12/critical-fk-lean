import CriticalFK.P212E61
import CriticalFK.P211Terminal
import CriticalFK.P211Crosscuts

/-! P212: cells of the full layer of a return are kept apart from the terminal cells by the full layer
of the root. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint LQGMetric
open scoped ENNReal Classical
namespace CriticalFK.P212
open S10

/-- The full layer of a node. -/
abbrev FL (N : HalfNode) : Layer := fullLayer N.domain N.mean N.field

section meas
variable {Ω : Type} [MeasurableSpace Ω] {V : Window} {h : Ω → Fld V} {N : Ω → HalfNode}

theorem MNode.full (hs : TwoValuedFamilySpec twoValuedFamily) (hh : Measurable h) (hN : MNode h N) :
    Measurable fun ω => FL (N ω) := by
  have hp : Measurable fun ω => ((N ω).domain, (N ω).mean * heightGap, 2 * heightGap, 2 * heightGap, h ω) :=
    hN.dom.prodMk ((hN.mean.mul_const heightGap).prodMk (measurable_const.prodMk
      (measurable_const.prodMk hh)))
  have hm := (hs.2 V).comp hp
  simpa only [Function.comp_def, hN.le, ite_true, FL, fullLayer, twoValued, hN.field] using hm

theorem meas_index (hs : TwoValuedFamilySpec twoValuedFamily) (hh : Measurable h) (hN : MNode h N) (l : ℕ) :
    MeasurableSet {ω | CellIndex (N ω).domain (FL (N ω)) l} :=
  (P202.measurableSet_cellIndex l).preimage (hN.dom.prodMk (hN.full hs hh))

theorem meas_fcell (hs : TwoValuedFamilySpec twoValuedFamily) (hh : Measurable h) (hN : MNode h N) (l : ℕ) :
    Measurable fun ω => cell (N ω).domain (FL (N ω)) l := by
  have h2 := (P202.measurable_cell l).comp (hN.dom.prodMk (hN.full hs hh))
  have e : (fun ω => cell (N ω).domain (FL (N ω)) l) =
    (fun p : Window × Layer => cell p.1 p.2 l) ∘ fun ω => ((N ω).domain, FL (N ω)) := rfl
  rw [e]; exact h2

/-- Disjoint closures, by a uniform distance of the rational points. -/
theorem closure_disjoint_iff {A B : Window} (hA : Bornology.IsBounded (points A)) :
    Disjoint (closure (points A)) (closure (points B)) ↔ ∃ k : ℕ, ∀ n m, rationalPoint n ∈ points A →
      rationalPoint m ∈ points B → 1 / ((k : ℝ) + 1) ≤ dist (rationalPoint n) (rationalPoint m) := by
  constructor
  · intro h
    obtain ⟨δ, hδ, hs⟩ := (hA.isCompact_closure).exists_cthickening_subset_open
      isClosed_closure.isOpen_compl (disjoint_left.1 h)
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hδ
    refine ⟨k, fun n m hn hm => ?_⟩
    by_contra hd
    have : rationalPoint m ∈ Metric.cthickening δ (closure (points A)) :=
      Metric.closedBall_subset_cthickening (subset_closure hn) δ (by
        rw [Metric.mem_closedBall, dist_comm]; linarith)
    exact hs this (subset_closure hm)
  · rintro ⟨k, h⟩
    have hk : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    refine disjoint_left.2 fun z hz hz' => ?_
    have key : ∀ C : Window, z ∈ closure (points C) → ∃ n, rationalPoint n ∈ points C ∧
        dist (rationalPoint n) z < 1 / ((k : ℝ) + 1) / 2 := fun C hC => by
      obtain ⟨w, hw, hwz⟩ := Metric.mem_closure_iff.1 hC _ (half_pos hk)
      obtain ⟨u, hu, n, rfl⟩ := P202.denseRange_rationalPoint.inter_open_nonempty
        (points C ∩ Metric.ball z (1 / ((k : ℝ) + 1) / 2)) (C.isOpen.inter Metric.isOpen_ball)
        ⟨w, hw, by rwa [Metric.mem_ball, dist_comm]⟩
      exact ⟨n, hu.1, hu.2⟩
    obtain ⟨n, hn, h1⟩ := key A hz
    obtain ⟨m, hm, h2⟩ := key B hz'
    have := h n m hn hm
    have h3 := dist_triangle_right (rationalPoint n) (rationalPoint m) z
    linarith

theorem meas_disjoint {Ω : Type*} [MeasurableSpace Ω] {f g : Ω → Window} (hf : Measurable f)
    (hg : Measurable g) (hb : ∀ ω, Bornology.IsBounded (points (f ω))) :
    MeasurableSet {ω | Disjoint (closure (points (f ω))) (closure (points (g ω)))} := by
  simp only [closure_disjoint_iff (hb _)]
  have : {ω | ∃ k : ℕ, ∀ n m, rationalPoint n ∈ points (f ω) → rationalPoint m ∈ points (g ω) →
      1 / ((k : ℝ) + 1) ≤ dist (rationalPoint n) (rationalPoint m)} =
      ⋃ k : ℕ, ⋂ n, ⋂ m, ({ω | rationalPoint n ∈ points (f ω)}ᶜ ∪ ({ω | rationalPoint m ∈ points (g ω)}ᶜ ∪
        {_ω | 1 / ((k : ℝ) + 1) ≤ dist (rationalPoint n) (rationalPoint m)})) := by
    ext ω; simp only [mem_ofPred_eq, mem_iUnion, mem_iInter, mem_union, mem_compl_iff, imp_iff_not_or]
  rw [this]
  exact .iUnion fun k => .iInter fun n => .iInter fun m => ((P201.meas_mem _).preimage hf).compl.union
    (((P201.meas_mem _).preimage hg).compl.union (.const _))

/-- The full layer of the node stays in the closed domain. -/
def Keeps (N : HalfNode) : Prop := (FL N).trace ⊆ closure (points N.domain)

theorem keeps_iff (A : Layer) (W : Window) : A.trace ⊆ closure (points W) ↔
    ∀ n, (A.trace ∩ (P201.bl n : Set ℂ)).Nonempty → ∃ m, rationalPoint m ∈ (P201.bl n : Set ℂ) ∧
      rationalPoint m ∈ points W := by
  constructor
  · rintro h n ⟨z, hz, hn⟩
    obtain ⟨w, hw, hw'⟩ := mem_closure_iff.1 (h hz) _ (P201.bl n).isOpen hn
    obtain ⟨_, hu, m, rfl⟩ := P202.denseRange_rationalPoint.inter_open_nonempty _
      ((P201.bl n).isOpen.inter W.isOpen) ⟨w, hw, hw'⟩
    exact ⟨m, hu⟩
  · intro h z hz
    by_contra hn
    obtain ⟨n, h1, h2⟩ := P201.exists_bl isClosed_closure.isOpen_compl hn
    obtain ⟨m, h3, h4⟩ := h n ⟨z, hz, h1⟩
    exact h2 h3 (subset_closure h4)

theorem meas_keeps (hs : TwoValuedFamilySpec twoValuedFamily) (hh : Measurable h) (hN : MNode h N) :
    MeasurableSet {ω | Keeps (N ω)} := by
  unfold Keeps
  simp only [keeps_iff, ofPred_forall]
  refine .iInter fun n => meas_imp ((P202.measurable_layer_hit (P201.bl n).isOpen).preimage
    (hN.full hs hh)) ?_
  simp only [ofPred_exists]
  exact .iUnion fun m => (MeasurableSet.const _).inter ((P201.meas_mem _).preimage hN.dom)

/-- The cells of the full layer of a child of value `c` do not touch the children of other value. -/
def Sep (c : ℝ) (N : HalfNode) : Prop := ∀ j k l : ℕ, (nextHalf c N j).present = true →
  (nextHalf c N j).mean = c → (nextHalf c N k).present = true → ¬ (nextHalf c N k).mean = c →
    CellIndex (nextHalf c N j).domain (FL (nextHalf c N j)) l →
      Disjoint (closure (points (nextHalf c N k).domain))
        (closure (points (cell (nextHalf c N j).domain (FL (nextHalf c N j)) l)))

theorem meas_sep (hs : TwoValuedFamilySpec twoValuedFamily) (hh : Measurable h)
    (hV : Bornology.IsBounded (points V)) (hN : MNode h N) (c : ℝ) : MeasurableSet {ω | Sep c (N ω)} := by
  unfold Sep
  simp only [ofPred_forall]
  refine .iInter fun j => .iInter fun k => .iInter fun l => ?_
  have hj := hN.next hs hh c j
  have hk := hN.next hs hh c k
  exact meas_imp (meas_present hj) (meas_imp (meas_mean hj c) (meas_imp (meas_present hk)
    (meas_imp (meas_mean hk c).compl (meas_imp (meas_index hs hh hj l)
      (meas_disjoint hk.dom (meas_fcell hs hh hj l) fun ω => hV.subset (hk.le ω))))))
end meas

/-- A Borel property of almost every root holds at every live node. -/
theorem nodes_all (h1 : U6_1a)
    (hJ : ∀ U : Window, IsJordanWindow U → ∀ c : ℝ, ∀ᵐ h ∂gffLaw U (fun _ => c * heightGap),
      ∀ n, CellIndex U (halfLayer U c h) n → IsJordanWindow (cell U (halfLayer U c h) n))
    (c : ℝ) (p : HalfNode → Prop)
    (hm : ∀ (Ω : Type) [MeasurableSpace Ω] (V : Window) (h : Ω → Fld V) (N : Ω → HalfNode),
      Measurable h → Bornology.IsBounded (points V) → MNode h N → MeasurableSet {ω | p (N ω)})
    (hr : ∀ V : Window, IsJordanWindow V → ∀ d : ℝ,
      ∀ᵐ k ∂gffLaw V (fun _ => d * heightGap), p (rootNode V d k)) (a : List ℕ) :
    ∀ V : Window, IsJordanWindow V → ∀ d : ℝ, ∀ᵐ k ∂gffLaw V (fun _ => d * heightGap),
      (run c (rootNode V d k) a).present = true → (run c (rootNode V d k) a).active = true →
        p (run c (rootNode V d k) a) := by
  induction a with
  | nil => exact fun V hV d => (hr V hV d).mono fun k hk _ _ => hk
  | cons i a ih =>
    intro V hV d
    have h0 := P202.heightGap_pos'
    have hVd := isDirichlet_of_jordan hV
    have := P202.isProbability_gff (P202.admissible_of_dirichlet hVd) (d * heightGap)
    have hF := half_map h1 hVd d
    let q : HalfNode → Prop := fun N => (run c N a).present = true → (run c N a).active = true → p (run c N a)
    have hmain : ∀ᵐ k ∂gffLaw V (fun _ => d * heightGap),
        CellIndex V (halfLayer V d k) i → q (cellNode V i (halfLayer V d k, k)) := by
      refine up (p := fun A k => CellIndex V A i → q (cellNode V i (A, k))) _ hF.1 ?_ ?_
      · have h2 := (mnode_cell (V := V) i).run h1.1 measurable_snd c a
        exact meas_imp ((P202.measurableSet_cellIndex i).preimage
          ((measurable_const (a := V)).prodMk measurable_fst))
          (meas_imp (meas_present h2) (meas_imp (meas_active h2) (hm _ _ _ _ measurable_snd hV.2 h2)))
      · filter_upwards [ae_cells hVd hF, hJ V hV d] with S hc hj
        by_cases hi : CellIndex V (halfLayer V d S) i
        swap
        · exact ae_of_all _ fun T h => absurd h hi
        obtain ⟨-, -, hlaw⟩ := hc i hi
        have hdl : (halfLayer V d S).label i =
            (halfLayer V d S).label i / heightGap * heightGap := by field_simp
        have h2 := ih _ (hj i hi) ((halfLayer V d S).label i / heightGap)
        rw [← hdl, ← hlaw] at h2
        exact (ae_of_ae_map (Lib.N2_3R.measurable_restrictField
          (P202.cell_le' _ _ _)).aemeasurable h2).mono fun T hT _ => hT
    filter_upwards [hmain] with k hk hp ha
    obtain ⟨h3, h4⟩ := run_live (N := nextHalf c (rootNode V d k) i) hp ha
    have h5 := (of_decide_eq_true h4 : _ ∧ _ ∧ _)
    have e := next_root c d k i h5.1.2.2 h5.2.1 h5.2.2
    have h6 := hk h5.1.2.2
    rw [← e] at h6
    exact h6 hp ha

theorem jordan_cells (h2 : L6_5) : ∀ U : Window, IsJordanWindow U → ∀ c : ℝ,
    ∀ᵐ h ∂gffLaw U (fun _ => c * heightGap), ∀ n, CellIndex U (halfLayer U c h) n →
      IsJordanWindow (cell U (halfLayer U c h) n) := by
  intro U hU c
  obtain ⟨x, y, hxy⟩ := exists_ordinary hU
  exact (h2.2.1.fixed hU c (fun _ => x) (fun _ => y) fun _ => hxy).mono fun h hh n hn => (hh.2.2.1 n hn).1

theorem full_map (h1 : U6_1a) {V : Window} (hV : IsDirichletDomain V) (c : ℝ) :
    TwoValuedMap V (c * heightGap) (2 * heightGap) (2 * heightGap) (fullLayer V c) := by
  have h0 := P202.heightGap_pos'
  exact (h1.2.1 V hV (c * heightGap) (2 * heightGap) (2 * heightGap) (by linarith) (by linarith)
    (by linarith)).1

theorem mem_fr {W : Window} {z : ℂ} : z ∈ frontier (points W) ↔ z ∈ closure (points W) ∧ z ∉ points W := by
  rw [frontier, show interior (points W) = points W from W.isOpen.interior_eq]; rfl

theorem frontier_pt {W : Window} {z : ℂ} (hz : z ∈ frontier (points W)) : pt z ∈ frontier (onSphere W) := by
  have hc : Continuous (pt : ℂ → Sph) := OnePoint.continuous_coe
  rw [frontier, (P211.isOpen_onSphere W).interior_eq]
  rw [mem_fr] at hz
  refine ⟨image_closure_subset_closure_image hc ⟨z, hz.1, rfl⟩, ?_⟩
  rintro ⟨w, hw, e⟩
  exact hz.2 (P202.pt_inj e ▸ hw)

/-- The cells of the full layer have disjoint closures. -/
theorem full_disjoint (h1 : U6_1a) {U : Window} (hU : IsJordanWindow U) (c : ℝ) :
    ∀ᵐ h ∂gffLaw U (fun _ => c * heightGap), ∀ n m, CellIndex U (fullLayer U c h) n →
      CellIndex U (fullLayer U c h) m → n ≠ m →
        Disjoint (closure (points (cell U (fullLayer U c h) n)))
          (closure (points (cell U (fullLayer U c h) m))) := by
  have hUd := isDirichlet_of_jordan hU
  have h2 := ae_of_ae_map (full_map h1 hUd c).1.aemeasurable (h1.2.2.1 U hUd hU.2 (c * heightGap))
  filter_upwards [h2] with h hh n m hn hm hnm
  obtain ⟨Γ, ⟨-, hd⟩, e, he⟩ := hh
  refine disjoint_left.2 fun z hz hz' => ?_
  have hdis : ∀ {a b}, a ≠ b → Disjoint (points (cell U (fullLayer U c h) a))
      (points (cell U (fullLayer U c h) b)) := fun hab =>
    disjoint_left.2 fun w h1 h2 => hab (P202.cell_unique h1 h2)
  have f1 : z ∈ frontier (points (cell U (fullLayer U c h) n)) := by
    rw [mem_fr]
    exact ⟨hz, fun h' => disjoint_left.1 (P211.closure_disj (cell U (fullLayer U c h) n).isOpen
      (hdis hnm)) h' hz'⟩
  have f2 : z ∈ frontier (points (cell U (fullLayer U c h) m)) := by
    rw [mem_fr]
    exact ⟨hz', fun h' => disjoint_left.1 (P211.closure_disj (cell U (fullLayer U c h) m).isOpen
      (hdis hnm.symm)) h' hz⟩
  have hne : e ⟨n, hn⟩ ≠ e ⟨m, hm⟩ := fun h => hnm (congrArg Subtype.val (e.injective h))
  refine disjoint_left.1 (hd _ _ hne) ?_ ((he ⟨m, hm⟩).2 ▸ frontier_pt f2)
  exact (he ⟨n, hn⟩).2 ▸ frontier_pt f1

end CriticalFK.P212
