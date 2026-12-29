import CriticalFK.P202Measurable
import CriticalFK.P201Window
import CriticalFK.P214Sweep
import IGBlueprint.Lib.N21_2FieldSequence

/-! P212: runs of the stopped sweep from an arbitrary node; measurability of the data of a node which
depends on a parameter; containment of a closed cell in an open window as a Borel event. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal Classical
namespace CriticalFK.P212
open S10

theorem restrictField_id (U : Window) (h : Fld U) : restrictField U h = h := by
  apply DFunLike.ext
  intro φ
  rw [Lib.N2_3R.restrictField_apply le_rfl]
  congr 1
  ext z
  exact MoT.S03F1.asTest_apply le_rfl φ z

/-- The run of the sweep with base height `c` from the node `N`. -/
def run (c : ℝ) (N : HalfNode) (a : List ℕ) : HalfNode := a.foldl (nextHalf c) N

theorem run_cons (c : ℝ) (N : HalfNode) (i : ℕ) (a : List ℕ) :
    run c N (i :: a) = run c (nextHalf c N i) a := rfl

theorem run_concat (c : ℝ) (N : HalfNode) (a b : List ℕ) :
    run c N (a ++ b) = run c (run c N a) b := List.foldl_append

theorem run_live {c : ℝ} {N : HalfNode} {a : List ℕ} (hp : (run c N a).present = true)
    (ha : (run c N a).active = true) : N.present = true ∧ N.active = true := by
  induction a generalizing N with
  | nil => exact ⟨hp, ha⟩
  | cons i a ih => exact P214.nextHalf_present_parent c N i (ih hp ha).1

/-- A node which depends measurably on a parameter and reads one field on a fixed window. -/
structure MNode {Ω : Type*} [MeasurableSpace Ω] {V : Window} (h : Ω → Fld V)
    (N : Ω → HalfNode) : Prop where
  dom : Measurable fun ω => (N ω).domain
  mean : Measurable fun ω => (N ω).mean
  pres : Measurable fun ω => (N ω).present
  act : Measurable fun ω => (N ω).active
  le : ∀ ω, (N ω).domain ≤ V
  field : ∀ ω, (N ω).field = restrictField (N ω).domain (h ω)

variable {Ω : Type*} [MeasurableSpace Ω] {V : Window} {h : Ω → Fld V} {N : Ω → HalfNode}

theorem MNode.layer (hs : TwoValuedFamilySpec twoValuedFamily) (hh : Measurable h) (hN : MNode h N) :
    Measurable fun ω => halfLayer (N ω).domain (N ω).mean (N ω).field := by
  have hp : Measurable fun ω => ((N ω).domain, (N ω).mean * heightGap, heightGap, heightGap, h ω) :=
    hN.dom.prodMk ((hN.mean.mul_const heightGap).prodMk (measurable_const.prodMk
      (measurable_const.prodMk hh)))
  have hm := (hs.2 V).comp hp
  simpa only [Function.comp_def, hN.le, ite_true, halfLayer, twoValued, hN.field] using hm

theorem next_le (c : ℝ) (N : HalfNode) (i : ℕ) : (nextHalf c N i).domain ≤ N.domain :=
  P214.nextHalf_domain_subset c N i

theorem next_field (c : ℝ) (N : HalfNode) (i : ℕ) (k : Fld V) (hle : N.domain ≤ V)
    (hf : N.field = restrictField N.domain k) :
    (nextHalf c N i).field = restrictField (nextHalf c N i).domain k := by
  have h1 : (nextHalf c N i).field = restrictField (nextHalf c N i).domain N.field := rfl
  rw [h1, hf]
  exact Lib.N21_2.restrictField_trans (next_le c N i) hle k

section data
variable (N : Ω → HalfNode) (c : ℝ) (i : ℕ)
    (hD : Measurable fun ω => (N ω).domain) (hP : Measurable fun ω => (N ω).present)
    (hA : Measurable fun ω => (N ω).active)
    (hL : Measurable fun ω => halfLayer (N ω).domain (N ω).mean (N ω).field)
include hD hL

theorem next_dom : Measurable fun ω => (nextHalf c (N ω) i).domain := by
  have h : Measurable fun ω => (((N ω).domain,
    halfLayer (N ω).domain (N ω).mean (N ω).field) : Window × Layer) := hD.prodMk hL
  have h2 := (P202.measurable_cell i).comp h
  have e : ∀ ω, (nextHalf c (N ω) i).domain =
    cell (N ω).domain (halfLayer (N ω).domain (N ω).mean (N ω).field) i := fun _ => rfl
  simp only [e]
  exact h2

omit hD in
theorem next_mean : Measurable fun ω => (nextHalf c (N ω) i).mean :=
  ((P202.measurable_label_apply i).comp hL).div_const _

include hP hA

theorem next_live : MeasurableSet {ω | (N ω).present = true ∧ (N ω).active = true ∧
      CellIndex (N ω).domain (halfLayer (N ω).domain (N ω).mean (N ω).field) i} :=
  (measurableSet_eq_fun hP measurable_const).inter
    ((measurableSet_eq_fun hA measurable_const).inter
      ((P202.measurableSet_cellIndex i).preimage (hD.prodMk hL)))

theorem next_pres : Measurable fun ω => (nextHalf c (N ω) i).present := by
  apply measurable_to_bool
  convert next_live N i hD hP hA hL using 1
  ext ω
  exact decide_eq_true_iff

theorem next_act : Measurable fun ω => (nextHalf c (N ω) i).active := by
  apply measurable_to_bool
  have hm := next_mean N c i hL
  convert (next_live N i hD hP hA hL).inter
    ((measurableSet_eq_fun hm (measurable_const (a := c - 2))).compl.inter
      (measurableSet_eq_fun hm (measurable_const (a := c + 2))).compl) using 1
  ext ω
  exact decide_eq_true_iff

end data

theorem MNode.next (hs : TwoValuedFamilySpec twoValuedFamily) (hh : Measurable h) (hN : MNode h N)
    (c : ℝ) (i : ℕ) : MNode h fun ω => nextHalf c (N ω) i :=
  have hL := hN.layer hs hh
  ⟨next_dom N c i hN.dom hL, next_mean N c i hL, next_pres N c i hN.dom hN.pres hN.act hL,
    next_act N c i hN.dom hN.pres hN.act hL, fun ω => (next_le c _ i).trans (hN.le ω),
    fun ω => next_field c _ i _ (hN.le ω) (hN.field ω)⟩

theorem MNode.run (hs : TwoValuedFamilySpec twoValuedFamily) (hh : Measurable h) (hN : MNode h N)
    (c : ℝ) (a : List ℕ) : MNode h fun ω => P212.run c (N ω) a := by
  induction a generalizing N with
  | nil => exact hN
  | cons i a ih => exact ih (hN.next hs hh c i)

/-- The closure of `A` lies in `B`, by a uniform margin at the rational points. -/
theorem closure_sub_iff {A B : Window} (hA : Bornology.IsBounded (points A)) :
    closure (points A) ⊆ points B ↔ ∃ k : ℕ, ∀ n, rationalPoint n ∈ points A →
      Metric.ball (rationalPoint n) (1 / ((k : ℝ) + 1)) ⊆ points B := by
  constructor
  · intro h
    obtain ⟨δ, hδ, hs⟩ := (hA.isCompact_closure).exists_cthickening_subset_open B.isOpen h
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hδ
    refine ⟨k, fun n hn => (Subset.trans ?_ hs)⟩
    exact (Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall hk.le)).trans
      (Metric.closedBall_subset_cthickening (subset_closure hn) δ)
  · rintro ⟨k, h⟩ z hz
    have hk : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    obtain ⟨w, hw, hwz⟩ := Metric.mem_closure_iff.1 hz _ hk
    obtain ⟨u, hu, n, rfl⟩ := P202.denseRange_rationalPoint.inter_open_nonempty
      (points A ∩ Metric.ball z (1 / ((k : ℝ) + 1))) (A.isOpen.inter Metric.isOpen_ball)
      ⟨w, hw, by rwa [Metric.mem_ball, dist_comm]⟩
    exact h n hu.1 (by rw [Metric.mem_ball, dist_comm]; exact Metric.mem_ball.1 hu.2)

/-- Containment of the closure as a Borel event. -/
theorem meas_closure_sub {f g : Ω → Window} (hf : Measurable f) (hg : Measurable g)
    (hb : ∀ ω, Bornology.IsBounded (points (f ω))) :
    MeasurableSet {ω | closure (points (f ω)) ⊆ points (g ω)} := by
  simp only [closure_sub_iff (hb _)]
  have : {ω | ∃ k : ℕ, ∀ n, rationalPoint n ∈ points (f ω) →
      Metric.ball (rationalPoint n) (1 / ((k : ℝ) + 1)) ⊆ points (g ω)} =
      ⋃ k : ℕ, ⋂ n, ({ω | rationalPoint n ∈ points (f ω)}ᶜ ∪
        {ω | Metric.ball (rationalPoint n) (1 / ((k : ℝ) + 1)) ⊆ points (g ω)}) := by
    ext ω; simp only [mem_ofPred_eq, mem_iUnion, mem_iInter, mem_union, mem_compl_iff, imp_iff_not_or]
  rw [this]
  exact .iUnion fun k => .iInter fun n => ((P201.meas_mem _).preimage hf).compl.union
    ((P201.meas_sub Metric.isOpen_ball).preimage hg)

end CriticalFK.P212
