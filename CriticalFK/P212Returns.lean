import CriticalFK.P212Fibre
import CriticalFK.P212Reflect
import CriticalFK.P212Literature
import CriticalFK.S10StatementsFans
import CriticalFK.S10StatementsWalls

/-! P212: E6.1. In the root caller the second half-layers are reflected at the means of the first
half-cells; this exchanges returns with terminal cells, which are cells of the full layer and stay
away from the rim. The recursive callers follow by conditioning on the first layer. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint LQGMetric
open scoped ENNReal Classical
namespace CriticalFK.P212
open S10

/-- Every return below the node has its closure in the open caller. -/
def Contain (c : ℝ) (N : HalfNode) : Prop := ∀ i j : ℕ, (run c N [i, j]).present = true →
  (run c N [i, j]).mean = c → closure (points (run c N [i, j]).domain) ⊆ points N.domain

/-- The statement at the address `a` below the node. -/
def Good (c : ℝ) (N : HalfNode) (a : List ℕ) : Prop :=
  (run c N a).present = true → (run c N a).active = true → (run c N a).mean = c →
    Contain c (run c N a)

section meas
variable {Ω : Type*} [MeasurableSpace Ω] {V : Window} {h : Ω → Fld V} {N : Ω → HalfNode}

theorem meas_present (hN : MNode h N) : MeasurableSet {ω | (N ω).present = true} :=
  measurableSet_eq_fun hN.pres measurable_const
theorem meas_active (hN : MNode h N) : MeasurableSet {ω | (N ω).active = true} :=
  measurableSet_eq_fun hN.act measurable_const
theorem meas_mean (hN : MNode h N) (e : ℝ) : MeasurableSet {ω | (N ω).mean = e} :=
  measurableSet_eq_fun hN.mean measurable_const

theorem meas_imp {p q : Ω → Prop} (hp : MeasurableSet {ω | p ω}) (hq : MeasurableSet {ω | q ω}) :
    MeasurableSet {ω | p ω → q ω} := by
  simp only [imp_iff_not_or]
  exact hp.compl.union hq

theorem meas_contain (hs : TwoValuedFamilySpec twoValuedFamily) (hh : Measurable h)
    (hV : Bornology.IsBounded (points V)) (hN : MNode h N) (c : ℝ) :
    MeasurableSet {ω | Contain c (N ω)} := by
  unfold Contain
  simp only [ofPred_forall]
  refine .iInter fun i => .iInter fun j => ?_
  have h2 := hN.run hs hh c [i, j]
  exact meas_imp (meas_present h2) (meas_imp (meas_mean h2 c)
    (meas_closure_sub h2.dom hN.dom fun ω => hV.subset (h2.le ω)))

theorem meas_good (hs : TwoValuedFamilySpec twoValuedFamily) (hh : Measurable h)
    (hV : Bornology.IsBounded (points V)) (hN : MNode h N) (c : ℝ) (a : List ℕ) :
    MeasurableSet {ω | Good c (N ω) a} := by
  have h2 := hN.run hs hh c a
  exact meas_imp (meas_present h2) (meas_imp (meas_active h2) (meas_imp (meas_mean h2 c)
    (meas_contain hs hh hV h2 c)))
end meas

variable {V : Window}

/-- The live node of the cell `i` of the layer `A`. -/
def cellNode (V : Window) (i : ℕ) (q : Layer × Fld V) : HalfNode :=
  ⟨cell V q.1 i, q.1.label i / heightGap, restrictField (cell V q.1 i) q.2, true, true⟩

theorem mnode_cell (i : ℕ) : MNode (Prod.snd : Layer × Fld V → Fld V) (cellNode V i) :=
  ⟨(P202.measurable_cell i).comp ((measurable_const (a := V)).prodMk measurable_fst),
    ((P202.measurable_label_apply i).comp measurable_fst).div_const _, measurable_const,
    measurable_const, fun _ => P202.cell_le' _ _ _, fun _ => rfl⟩

theorem mnode_root (W : Window) (d : ℝ) : MNode (id : Fld W → Fld W) fun T => rootNode W d T :=
  ⟨measurable_const, measurable_const, measurable_const, measurable_const, fun _ => le_rfl,
    fun T => (restrictField_id W T).symm⟩

theorem cellNode_eq (i : ℕ) (q : Layer × Fld V) :
    cellNode V i q = rootNode (cell V q.1 i) (q.1.label i / heightGap)
      (restrictField (cell V q.1 i) q.2) := rfl

/-- The child of a root is the cell node as long as it is live. -/
theorem next_root (c d : ℝ) (k : Fld V) (i : ℕ) (hi : CellIndex V (halfLayer V d k) i)
    (h1 : (halfLayer V d k).label i / heightGap ≠ c - 2)
    (h2 : (halfLayer V d k).label i / heightGap ≠ c + 2) :
    nextHalf c (rootNode V d k) i = cellNode V i (halfLayer V d k, k) := by
  have e1 : (nextHalf c (rootNode V d k) i).present = true := decide_eq_true ⟨rfl, rfl, hi⟩
  have e2 : (nextHalf c (rootNode V d k) i).active = true :=
    decide_eq_true ⟨⟨rfl, rfl, hi⟩, h1, h2⟩
  have e3 : nextHalf c (rootNode V d k) i = ⟨cell V (halfLayer V d k) i,
    (halfLayer V d k).label i / heightGap, restrictField (cell V (halfLayer V d k) i) k,
    (nextHalf c (rootNode V d k) i).present, (nextHalf c (rootNode V d k) i).active⟩ := rfl
  rw [e3, e1, e2]; rfl

/-- The reflection in one cell: if the cells of the second layer with mean `2 d - c` stay away from
the outside of `V`, so do those with mean `c`. -/
theorem reflect_cell (h1 : U6_1a) {W : Window} (hW : IsDirichletDomain W)
    (d c : ℝ) (j : ℕ) (h : ∀ᵐ T ∂gffLaw W (fun _ => d * heightGap),
      (nextHalf c (rootNode W d T) j).present = true → (nextHalf c (rootNode W d T) j).mean = 2 * d - c →
        closure (points (nextHalf c (rootNode W d T) j).domain) ⊆ points V) :
    ∀ᵐ T ∂gffLaw W (fun _ => d * heightGap),
      (nextHalf c (rootNode W d T) j).present = true → (nextHalf c (rootNode W d T) j).mean = c →
        closure (points (nextHalf c (rootNode W d T) j).domain) ⊆ points V := by
  have h0 := P202.heightGap_pos'
  filter_upwards [ae_flip (P202.admissible_of_dirichlet hW) h, halfLayer_flip h1 hW d] with T ha hb hp hm
  have hi : CellIndex W (halfLayer W d T) j := (of_decide_eq_true hp).2.2
  have hi' : CellIndex W (halfLayer W d (flipF (d * heightGap) T)) j := by
    unfold CellIndex rawCell at hi ⊢
    rwa [hb.1]
  have hc : cell W (halfLayer W d (flipF (d * heightGap) T)) j = cell W (halfLayer W d T) j := by
    unfold cell CellIndex rawCell
    rw [hb.1]
  have hm' : (halfLayer W d T).label j / heightGap = c := hm
  have := ha (decide_eq_true ⟨rfl, rfl, hi'⟩) (by
    show (halfLayer W d (flipF (d * heightGap) T)).label j / heightGap = _
    rw [hb.2 j hi, sub_div, hm']
    field_simp)
  have e : (nextHalf c (rootNode W d (flipF (d * heightGap) T)) j).domain =
      (nextHalf c (rootNode W d T) j).domain := hc
  rwa [e] at this

end CriticalFK.P212
