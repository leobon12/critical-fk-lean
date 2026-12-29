import CriticalFK.P1121Layer

/-! The agreement of layers is a jointly measurable property of window and field, hence it holds
at all vertices of the tree at once. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory IGBlueprint Bornology
open SupercriticalConformalCovariance SupercriticalConformalCovariance.ZBConformal
open scoped Classical
namespace CriticalFK.P1121
open S10

variable {p q : ℂ}

theorem meas_pn : Measurable fun W : Window => P201.pn W q := by
  refine P201.meas_win_iff fun n => ?_
  by_cases hn : q ∈ P201.bl n
  · convert MeasurableSet.empty using 1
    ext W
    exact ⟨fun h => (h hn).2 rfl, fun h => h.elim⟩
  · convert P201.meas_sub (P201.bl n).isOpen using 1
    ext W
    exact ⟨fun h z hz => (h hz).1, fun h z hz => ⟨h hz, fun e => hn (e ▸ hz)⟩⟩

theorem meas_front : MeasurableSet {W : Window | q ∈ frontier (points W)} := by
  have e : {W : Window | q ∈ frontier (points W)} =
      ⋂ n : ℕ, {W : Window | (frontier (points W) ∩ Metric.ball q (1 / ((n : ℝ) + 1))).Nonempty} := by
    ext W
    rw [mem_iInter]
    constructor
    · exact fun h n => ⟨q, h, Metric.mem_ball_self Nat.one_div_pos_of_nat⟩
    · intro h
      show q ∈ frontier (points W)
      rw [← (isClosed_frontier (s := points W)).closure_eq, Metric.mem_closure_iff]
      intro ε hε
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
      obtain ⟨z, hz, hz'⟩ := h n
      exact ⟨z, hz, by rw [dist_comm]; exact (Metric.mem_ball.1 hz').trans hn⟩
  rw [e]
  exact MeasurableSet.iInter fun n => P38.measurableSet_window_frontier_meets Metric.isOpen_ball

/-- The pulled layer, in a fixed ambient window. -/
def ambT (p q : ℂ) (V : Window) (x : Window × ℝ × Fld V) : Layer := tgt p q x.1 (P202.firstLayer V x)

/-- The layer of the pulled field, in a fixed ambient window. -/
def ambS (p q : ℂ) (V : Window) (x : Window × ℝ × Fld V) : Layer :=
  P38.conformalSourceLayer (g_conf p q) V (P201.pn x.1 q, x.2.1, x.2.2)

theorem meas_ambT (hF : TwoValuedFamilySpec twoValuedFamily) (V : Window) : Measurable (ambT p q V) := by
  have h1 : Measurable fun x : Window × ℝ × Fld V => (P201.pn x.1 q, P202.firstLayer V x) :=
    (meas_pn.comp measurable_fst).prodMk (P202.measurable_firstLayer hF V)
  change Measurable ((fun y : Window × Layer =>
    P38.conformalPullLayer (P38.conformalPullWindow (g_conf p q) y.1) y.1 (g p q) y.2) ∘
      (fun x : Window × ℝ × Fld V => (P201.pn x.1 q, P202.firstLayer V x)))
  exact Measurable.comp (P38.measurable_conformalPullLayer_varying (g_conf p q)) h1

theorem meas_ambS (hF : TwoValuedFamilySpec twoValuedFamily) (V : Window) : Measurable (ambS p q V) := by
  have h1 : Measurable fun x : Window × ℝ × Fld V => (P201.pn x.1 q, x.2.1, x.2.2) :=
    (meas_pn.comp measurable_fst).prodMk measurable_snd
  exact (P38.measurable_conformalSourceLayer hF (g_conf p q) V).comp h1

theorem meas_pull (V : Window) : Measurable fun x : Window × ℝ × Fld V => pull p q x.1 := by
  have h1 : Measurable fun x : Window × ℝ × Fld V => P201.pn x.1 q := meas_pn.comp measurable_fst
  exact (P38.measurable_conformalPullWindow (g_conf p q)).comp h1

theorem ambT_eq {V : Window} {x : Window × ℝ × Fld V} (hx : x.1 ≤ V) :
    ambT p q V x = tgt p q x.1 (P38.rootLayer x.1 x.2.1 (restrictField x.1 x.2.2)) :=
  congrArg (tgt p q x.1) (P202.firstLayer_of_le hx)

theorem ambS_eq {V : Window} {x : Window × ℝ × Fld V} (hx : x.1 ≤ V) :
    ambS p q V x = src p q x.1 x.2.1 (restrictField x.1 x.2.2) := by
  have h1 := P38.conformalSourceLayer_of_le (g_conf p q) (Z := V)
    (p := (P201.pn x.1 q, x.2.1, x.2.2)) ((P201.pn_le _ _).trans hx) (pn_co q x.1)
  refine h1.trans ?_
  unfold src fl
  rw [P202.restrict_restrict hx (P201.pn_le _ _)]
  rfl

theorem meas_same {X : Type} [MeasurableSpace X] {U : X → Window} {B A : X → Layer}
    (hU : Measurable U) (hB : Measurable B) (hA : Measurable A) :
    MeasurableSet {x | Same (U x) (B x) (A x)} := by
  have hl : MeasurableSet {x | ∀ i, CellIndex (U x) (A x) i → (B x).label i = (A x).label i} := by
    simp only [ofPred_forall]
    exact MeasurableSet.iInter fun i => ((hU.prodMk hA) (P202.measurableSet_cellIndex i)).imp
      (measurableSet_eq_fun ((P201.meas_lab i).comp hB) ((P201.meas_lab i).comp hA))
  exact (P38.measurableSet_layer_trace_eq hB hA).inter hl

theorem meas_ok (hF : TwoValuedFamilySpec twoValuedFamily) :
    P38.MeasurableLocalProperty (Ok p q) := by
  intro V
  have hs := meas_same (meas_pull (p := p) (q := q) V) (meas_ambS (p := p) (q := q) hF V)
    (meas_ambT (p := p) (q := q) hF V)
  have hZ : MeasurableSet {x : Window × ℝ × Fld V | x.1 ≤ V} :=
    measurable_fst (Lib.N25_1.measurableSet_le_window V)
  have hf : MeasurableSet {x : Window × ℝ × Fld V | q ∈ frontier (points x.1)} :=
    measurable_fst (meas_front (q := q))
  have e : {x : Window × ℝ × Fld V | x.1 ≤ V ∧ Ok p q x.1 x.2.1 (restrictField x.1 x.2.2)} =
      {x | x.1 ≤ V} ∩ ({x | q ∈ frontier (points x.1)} ∪
        {x | Same (pull p q x.1) (ambS p q V x) (ambT p q V x)}) := by
    ext x
    refine and_congr_right fun hx => ?_
    rw [mem_union, mem_ofPred_eq, mem_ofPred_eq, ambS_eq hx, ambT_eq hx, or_iff_not_imp_left]
    exact Iff.rfl
  rw [e]
  exact hZ.inter (hf.union hs)

/-- One event of full probability for all vertices of the tree of a bounded disk. -/
theorem ae_ok (h : S43.U6_1a) (hr : ∀ n, rationalPoint n ≠ q) {D : Window}
    (hD : S43.BoundedDisk D) (c : ℝ) :
    ∀ᵐ k ∂gffLaw D (fun _ => c), ∀ s, P38.ActiveNode D c k s →
      Ok p q (P38.nodeState D c k s).1 (P38.nodeState D c k s).2
        (restrictField (P38.nodeState D c k s).1 k) :=
  P38.ae_all_node_properties h.1 (meas_ok h.1) (fresh h hr) hD c

end CriticalFK.P1121
