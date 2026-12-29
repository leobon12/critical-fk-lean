import CriticalFK.P211Side

/-! Joint measurability when the stopping height, as well as the caller, varies. -/
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open scoped Classical
namespace CriticalFK.P215
open S10

variable {Ω : Type} [MeasurableSpace Ω] {V : Window} {h : Ω → Fld V}
  {N : Ω → HalfNode} {c : Ω → ℝ}

theorem mnode_next_variable (hs : TwoValuedFamilySpec twoValuedFamily)
    (hh : Measurable h) (hN : P212.MNode h N) (hc : Measurable c) (i : ℕ) :
    P212.MNode h (fun ω => nextHalf (c ω) (N ω) i) := by
  have hL := hN.layer hs hh
  have hd := P212.next_dom N 0 i hN.dom hL
  have hm := P212.next_mean N 0 i hL
  have hp := P212.next_pres N 0 i hN.dom hN.pres hN.act hL
  have hl := P212.next_live N i hN.dom hN.pres hN.act hL
  refine ⟨hd, hm, hp, ?_, fun ω => (P212.next_le (c ω) _ i).trans (hN.le ω),
    fun ω => P212.next_field (c ω) _ i _ (hN.le ω) (hN.field ω)⟩
  apply measurable_to_bool
  convert hl.inter ((measurableSet_eq_fun hm (hc.sub_const 2)).compl.inter
    (measurableSet_eq_fun hm (hc.add_const 2)).compl) using 1
  ext ω
  exact decide_eq_true_iff

theorem mnode_run_variable (hs : TwoValuedFamilySpec twoValuedFamily)
    (hh : Measurable h) (hN : P212.MNode h N) (hc : Measurable c) (a : List ℕ) :
    P212.MNode h (fun ω => P212.run (c ω) (N ω) a) := by
  induction a generalizing N with
  | nil => exact hN
  | cons i a ih => exact ih (mnode_next_variable hs hh hN hc i)

theorem mnode_sweep (hs : TwoValuedFamilySpec twoValuedFamily)
    (hh : Measurable h) (hN : P212.MNode h N) (a : List ℕ) :
    P212.MNode h (fun ω => sweepNode (N ω).domain (N ω).mean (N ω).field a) := by
  have hr : P212.MNode h (fun ω => rootNode (N ω).domain (N ω).mean (N ω).field) :=
    ⟨hN.dom, hN.mean, measurable_const, measurable_const, hN.le, hN.field⟩
  exact mnode_run_variable hs hh hr hN.mean a

end CriticalFK.P215
