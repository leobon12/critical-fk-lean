import CriticalFK.P211Comp
import CriticalFK.P211Transfer
import CriticalFK.P211Read
import CriticalFK.P211Shift
import CriticalFK.P212Contact

/-! P211: the facts about one node which are used for the walls, and their measurability. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint LQGMetric Metric
open scoped ENNReal Classical NNReal
namespace CriticalFK.P211
open S10

/-- The full cells stay off the rim. -/
def Rim (N : HalfNode) : Prop := ∀ n, CellIndex N.domain (FF N) n →
  closure (points (cell N.domain (FF N) n)) ⊆ points N.domain

/-- The half-cells reach the rim. -/
def Reach (N : HalfNode) : Prop := ∀ n, CellIndex N.domain (HL N) n →
  ¬ closure (points (cell N.domain (HL N) n)) ⊆ points N.domain

/-- Near every interior point of the half-layer there is a cell of each sign with two contacts. -/
def Link (N : HalfNode) : Prop := ∀ (b : Bool) (n : ℕ), (P201.bl n : Set ℂ) ⊆ points N.domain → Hit (HL N) n →
  ∃ i k l : ℕ, CellIndex N.domain (HL N) i ∧ (ch N i).mean = N.mean + sg b ∧
    (∃ m, rationalPoint m ∈ points (ch N i).domain ∧ rationalPoint m ∈ (P201.bl n : Set ℂ)) ∧
    Disjoint (closure (P201.bl k : Set ℂ)) (closure (P201.bl l : Set ℂ)) ∧
    ¬ closure (points ((ch N i).domain ⊓ P201.bl k)) ⊆ points N.domain ∧
    ¬ closure (points ((ch N i).domain ⊓ P201.bl l)) ⊆ points N.domain

/-- The full layer is the same for the field shifted by a period. -/
def Inv (N : HalfNode) : Prop := ∀ (z : ℤ) (n : ℕ),
  Hit (fullLayer N.domain (N.mean + 4 * z) (shift N.field (4 * z * heightGap))) n ↔ Hit (FF N) n

/-- The layers of the children and of the returns are good. -/
def Kids (N : HalfNode) : Prop := ∀ j, CellIndex N.domain (HL N) j → Two (ch N j) ∧
  ∀ i, CellIndex (ch N j).domain (HL (ch N j)) i → (ch (ch N j) i).mean = N.mean → Two (ch (ch N j) i)

/-- The facts about one node. -/
structure Nice (N : HalfNode) : Prop where
  two : Two N
  rim : Rim N
  reach : Reach N
  link : Link N
  comp : Comp2 N
  sel : Sel N
  inv : Inv N
  read : Reads N.domain (N.mean * heightGap) N.field
  kids : Kids N

section meas
variable {Ω : Type} [MeasurableSpace Ω] {V : Window} {h : Ω → Fld V} {N : Ω → HalfNode}

theorem mnode_ch (hs : TwoValuedFamilySpec twoValuedFamily) (hh : Measurable h) (hN : P212.MNode h N) (i : ℕ) :
    P212.MNode h fun ω => ch (N ω) i := by
  have h1 := hN.next hs hh 0 i
  exact ⟨h1.dom, h1.mean, measurable_const, measurable_const, h1.le, h1.field⟩

theorem meas_two_valued (hs : TwoValuedFamilySpec twoValuedFamily) (hh : Measurable h) (hN : P212.MNode h N)
    (a b : ℝ) : Measurable fun ω => twoValued (N ω).domain ((N ω).mean * heightGap) a b (N ω).field := by
  have hp : Measurable fun ω => ((N ω).domain, (N ω).mean * heightGap, a, b, h ω) :=
    hN.dom.prodMk ((hN.mean.mul_const heightGap).prodMk (measurable_const.prodMk
      (measurable_const.prodMk hh)))
  have hm := (hs.2 V).comp hp
  simpa only [Function.comp_def, hN.le, ite_true, twoValued, hN.field] using hm

theorem meas_hit {A : Ω → Layer} (hA : Measurable A) (n : ℕ) : MeasurableSet {ω | Hit (A ω) n} :=
  hA (P202.measurable_layer_hit (P201.bl n).isOpen)

theorem meas_iff {p q : Ω → Prop} (hp : MeasurableSet {ω | p ω}) (hq : MeasurableSet {ω | q ω}) :
    MeasurableSet {ω | p ω ↔ q ω} := by
  have : {ω | p ω ↔ q ω} = {ω | p ω → q ω} ∩ {ω | q ω → p ω} := by ext ω; exact iff_iff_implies_and_implies
  rw [this]; exact (P212.meas_imp hp hq).inter (P212.meas_imp hq hp)

theorem all_m {ι : Type} [Countable ι] {p : ι → Ω → Prop} (hp : ∀ i, MeasurableSet {ω | p i ω}) :
    MeasurableSet {ω | ∀ i, p i ω} := by
  have : {ω | ∀ i, p i ω} = ⋂ i, {ω | p i ω} := by ext ω; simp
  rw [this]; exact .iInter hp

theorem ex_m {ι : Type} [Countable ι] {p : ι → Ω → Prop} (hp : ∀ i, MeasurableSet {ω | p i ω}) :
    MeasurableSet {ω | ∃ i, p i ω} := by
  have : {ω | ∃ i, p i ω} = ⋃ i, {ω | p i ω} := by ext ω; simp
  rw [this]; exact .iUnion hp

theorem and_m {p q : Ω → Prop} (hp : MeasurableSet {ω | p ω}) (hq : MeasurableSet {ω | q ω}) :
    MeasurableSet {ω | p ω ∧ q ω} := hp.inter hq

theorem or_m {p q : Ω → Prop} (hp : MeasurableSet {ω | p ω}) (hq : MeasurableSet {ω | q ω}) :
    MeasurableSet {ω | p ω ∨ q ω} := hp.union hq

variable (hs : TwoValuedFamilySpec twoValuedFamily) (hh : Measurable h) (hN : P212.MNode h N)
include hs hh hN

theorem meas_index' (i : ℕ) : MeasurableSet {ω | CellIndex (N ω).domain (HL (N ω)) i} :=
  (P202.measurableSet_cellIndex i).preimage (hN.dom.prodMk (hN.layer hs hh))

theorem meas_two : MeasurableSet {ω | Two (N ω)} := by
  have h1 : Measurable fun ω => ((N ω).mean * heightGap) := hN.mean.mul_const _
  have h2 : MeasurableSet {ω | Good (N ω).domain (HL (N ω)) ((N ω).mean * heightGap) heightGap heightGap} := by
    have hp : Measurable fun ω => (((N ω).domain, HL (N ω)), (N ω).mean * heightGap, heightGap, heightGap) :=
      (hN.dom.prodMk (hN.layer hs hh)).prodMk (h1.prodMk (measurable_const.prodMk measurable_const))
    exact hp meas_good
  have h3 : MeasurableSet {ω | Good (N ω).domain (FF (N ω)) ((N ω).mean * heightGap)
      (2 * heightGap) (2 * heightGap)} := by
    have hp : Measurable fun ω => (((N ω).domain, FF (N ω)), (N ω).mean * heightGap, 2 * heightGap, 2 * heightGap) :=
      (hN.dom.prodMk (hN.full hs hh)).prodMk (h1.prodMk (measurable_const.prodMk measurable_const))
    exact hp meas_good
  have := and_m h2 h3
  convert this using 2
  ext ω; exact ⟨fun h => ⟨h.A, h.F⟩, fun h => ⟨h.1, h.2⟩⟩

theorem meas_rim (hV : Bornology.IsBounded (points V)) : MeasurableSet {ω | Rim (N ω)} := by
  unfold Rim; simp only [ofPred_forall]
  exact .iInter fun n => P212.meas_imp (P212.meas_index hs hh hN n)
    (P212.meas_closure_sub (P212.meas_fcell hs hh hN n) hN.dom fun ω =>
      hV.subset ((P202.cell_le' _ _ _).trans (hN.le ω)))

theorem meas_reach (hV : Bornology.IsBounded (points V)) : MeasurableSet {ω | Reach (N ω)} := by
  unfold Reach; simp only [ofPred_forall]
  exact .iInter fun n => P212.meas_imp (meas_index' hs hh hN n)
    (P212.meas_closure_sub (mnode_ch hs hh hN n).dom hN.dom fun ω =>
      hV.subset ((mnode_ch hs hh hN n).le ω)).compl

theorem meas_link (hV : Bornology.IsBounded (points V)) : MeasurableSet {ω | Link (N ω)} := by
  have hcl : ∀ i k, MeasurableSet {ω | ¬ closure (points ((ch (N ω) i).domain ⊓ P201.bl k)) ⊆
      points (N ω).domain} := fun i k =>
    (P212.meas_closure_sub (P201.meas_inf.comp ((mnode_ch hs hh hN i).dom.prodMk
      (measurable_const (a := P201.bl k)))) hN.dom fun ω =>
      hV.subset (inter_subset_left.trans ((mnode_ch hs hh hN i).le ω))).compl
  exact all_m fun b => all_m fun n => P212.meas_imp ((P201.meas_sub (P201.bl n).isOpen).preimage hN.dom)
    (P212.meas_imp (meas_hit (hN.layer hs hh) n) (ex_m fun i => ex_m fun k => ex_m fun l =>
      and_m (meas_index' hs hh hN i) (and_m (measurableSet_eq_fun (mnode_ch hs hh hN i).mean
        (hN.mean.add_const _)) (and_m (ex_m fun m => and_m ((P201.meas_mem _).preimage (mnode_ch hs hh hN i).dom)
          (.const _)) (and_m (.const _) (and_m (hcl i k) (hcl i l)))))))

theorem meas_comp : MeasurableSet {ω | Comp2 (N ω)} :=
  all_m fun n => meas_iff (meas_hit (hN.full hs hh) n) (or_m (meas_hit (hN.layer hs hh) n)
    (ex_m fun j => and_m (meas_index' hs hh hN j) (or_m (meas_hit ((mnode_ch hs hh hN j).layer hs hh) n)
      (ex_m fun i => and_m (meas_index' hs hh (mnode_ch hs hh hN j) i) (and_m
        (measurableSet_eq_fun (mnode_ch hs hh (mnode_ch hs hh hN j) i).mean hN.mean)
        (meas_hit ((mnode_ch hs hh (mnode_ch hs hh hN j) i).full hs hh) n))))))

theorem meas_sel : MeasurableSet {ω | Sel (N ω)} :=
  all_m fun b => all_m fun n => meas_iff (meas_hit (meas_two_valued hs hh hN _ _) n)
    (or_m (meas_hit (hN.layer hs hh) n) (ex_m fun j => and_m (meas_index' hs hh hN j) (and_m
      (measurableSet_eq_fun (mnode_ch hs hh hN j).mean (hN.mean.add_const _))
      (meas_hit ((mnode_ch hs hh hN j).full hs hh) n))))

omit hs hh in
theorem mnode_shift (z : ℤ) : P212.MNode (fun ω => shift (h ω) (4 * z * heightGap))
    fun ω => (⟨(N ω).domain, (N ω).mean + 4 * z, shift (N ω).field (4 * z * heightGap), true, true⟩ : HalfNode) :=
  ⟨hN.dom, hN.mean.add_const _, measurable_const, measurable_const, hN.le, fun ω => by
    show shift (N ω).field _ = _
    rw [hN.field, Lib.N21_2.restrict_shift (hN.le ω)]⟩

theorem meas_inv : MeasurableSet {ω | Inv (N ω)} := by
  unfold Inv; simp only [ofPred_forall]
  exact .iInter fun z => .iInter fun n => meas_iff
    (meas_hit ((mnode_shift hN z).full hs ((meas_shift _).comp hh)) n) (meas_hit (hN.full hs hh) n)

theorem meas_kids : MeasurableSet {ω | Kids (N ω)} :=
  all_m fun j => P212.meas_imp (meas_index' hs hh hN j) (and_m (meas_two hs hh (mnode_ch hs hh hN j))
    (all_m fun i => P212.meas_imp (meas_index' hs hh (mnode_ch hs hh hN j) i) (P212.meas_imp
      (measurableSet_eq_fun (mnode_ch hs hh (mnode_ch hs hh hN j) i).mean hN.mean)
      (meas_two hs hh (mnode_ch hs hh (mnode_ch hs hh hN j) i)))))

theorem meas_nice (hV : Bornology.IsBounded (points V)) : MeasurableSet {ω | Nice (N ω)} := by
  have : {ω | Nice (N ω)} = {ω | Two (N ω)} ∩ ({ω | Rim (N ω)} ∩ ({ω | Reach (N ω)} ∩ ({ω | Link (N ω)} ∩
      ({ω | Comp2 (N ω)} ∩ ({ω | Sel (N ω)} ∩ ({ω | Inv (N ω)} ∩
        ({ω | Reads (N ω).domain ((N ω).mean * heightGap) (N ω).field} ∩ {ω | Kids (N ω)}))))))) := by
    ext ω
    exact ⟨fun h => ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7, h.8, h.9⟩,
      fun ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ => ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩⟩
  rw [this]
  exact (meas_two hs hh hN).inter ((meas_rim hs hh hN hV).inter ((meas_reach hs hh hN hV).inter
    ((meas_link hs hh hN hV).inter ((meas_comp hs hh hN).inter ((meas_sel hs hh hN).inter
      ((meas_inv hs hh hN).inter ((meas_reads hh hN).inter (meas_kids hs hh hN))))))))
end meas
end CriticalFK.P211
