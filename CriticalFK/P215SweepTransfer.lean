import CriticalFK.P215SweepTopology
import CriticalFK.P215MeasNodes

/-! Measurable sweep geometry on wall-selected domains. Only countably many
addresses and basic open balls enter the transfer events. -/
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint
open scoped Classical
namespace CriticalFK.P215
open S10

theorem open_disjoint_layer_iff (V : Window) (A : Layer) :
    Disjoint (points V) A.trace ↔
      ∀ n, (P201.bl n : Set ℂ) ⊆ points V → ¬ P211.Hit A n := by
  constructor
  · intro h n hn ⟨z, hz, hzn⟩
    exact disjoint_left.mp h (hn hzn) hz
  · intro h
    refine disjoint_left.2 fun z hz hzA => ?_
    obtain ⟨n, hzn, hn⟩ := P201.exists_bl V.isOpen hz
    exact h n hn ⟨z, hzA, hzn⟩

theorem measurable_open_disjoint_layer {Ω : Type} [MeasurableSpace Ω]
    {V : Ω → Window} {A : Ω → Layer} (hV : Measurable V) (hA : Measurable A) :
    MeasurableSet {ω | Disjoint (points (V ω)) (A ω).trace} := by
  simp only [open_disjoint_layer_iff, ofPred_forall]
  exact .iInter fun n => P212.meas_imp
    ((P201.meas_sub (P201.bl n).isOpen).preimage hV)
    (hA (P202.measurable_layer_hit (P201.bl n).isOpen)).compl

theorem measurable_sweepGood (hs : TwoValuedFamilySpec twoValuedFamily)
    (Ω : Type) [MeasurableSpace Ω] (V : Window) (h : Ω → Fld V) (N : Ω → HalfNode)
    (hh : Measurable h) (_ : Bornology.IsBounded (points V)) (hN : P212.MNode h N) :
    MeasurableSet {ω | SweepGood (N ω)} := by
  unfold SweepGood
  simp only [ofPred_forall]
  refine .iInter fun a => ?_
  have hA := mnode_sweep hs hh hN a
  have hm : Measurable fun ω =>
      (((sweepNode (N ω).domain (N ω).mean (N ω).field a).domain,
        halfLayer (sweepNode (N ω).domain (N ω).mean (N ω).field a).domain
          (sweepNode (N ω).domain (N ω).mean (N ω).field a).mean
          (sweepNode (N ω).domain (N ω).mean (N ω).field a).field),
        (sweepNode (N ω).domain (N ω).mean (N ω).field a).mean * heightGap,
        heightGap, heightGap) :=
    (hA.dom.prodMk (hA.layer hs hh)).prodMk
      ((hA.mean.mul_const _).prodMk (measurable_const.prodMk measurable_const))
  exact P212.meas_imp (measurableSet_eq_fun hA.pres measurable_const)
    (P212.meas_imp (measurableSet_eq_fun hA.act measurable_const) (hm P211.meas_good))

theorem measurable_terminalOff (hs : TwoValuedFamilySpec twoValuedFamily)
    (Ω : Type) [MeasurableSpace Ω] (V : Window) (h : Ω → Fld V) (N : Ω → HalfNode)
    (hh : Measurable h) (_ : Bornology.IsBounded (points V)) (hN : P212.MNode h N) :
    MeasurableSet {ω | TerminalOff (N ω)} := by
  unfold TerminalOff IsTerminal
  simp only [ofPred_forall]
  refine .iInter fun a => ?_
  have hA := mnode_sweep hs hh hN a
  exact P212.meas_imp ((measurableSet_eq_fun hA.pres measurable_const).inter
    (measurableSet_eq_fun hA.act measurable_const))
    (measurable_open_disjoint_layer hA.dom (hN.full hs hh))

theorem ordinary_sweepGood (h1 : CriticalFK.S10.U6_1a) {V : Window}
    (hV : IsJordanWindow V) (d : ℝ) :
    ∀ᵐ k ∂gffLaw V (fun _ => d * heightGap), SweepGood (rootNode V d k) := by
  filter_upwards [P211.nodes_good (c := d) h1.1 (P211.dw_of_jordan hV)] with k hk
  unfold SweepGood
  intro a
  dsimp only
  intro hp hl
  have ha : k ∈ P211.alv V d a := ⟨hp, hl⟩
  simpa only [rootNode, P211.dom, P211.rec', P211.men, ha, ite_true] using (hk a ha).2

theorem ordinary_terminalOff (h1 : CriticalFK.S10.D6_6_kernel) {V : Window}
    (hV : IsJordanWindow V) (d : ℝ) :
    ∀ᵐ k ∂gffLaw V (fun _ => d * heightGap), TerminalOff (rootNode V d k) := by
  filter_upwards [(h1 V hV d).2] with k hk a ha
  obtain ⟨n, _, he⟩ := hk.2.1 a ha
  change Disjoint (points (sweepNode V d k a).domain) (fullLayer V d k).trace
  rw [he]
  exact disjoint_left.2 fun z hz hzA => (P214.cell_subset _ _ _ hz).2 hzA

theorem wall_sweep_geometry_of (h1 : CriticalFK.S10.U6_1a)
    (h2 : CriticalFK.S10.P6_1) (h3 : CriticalFK.S10.D6_6_kernel) :
    ∀ᵐ J ∂auxiliaryLaw, ∀ W, Occurs (walls false J) W → ∀ s : Side,
      IsJordanWindow (sideWindow W s) →
      SweepGood (P211.sideNode J W s) ∧ TerminalOff (P211.sideNode J W s) := by
  have hg := P211.walls_all (q := SweepGood) (measurable_sweepGood h1.1)
    (fun _ hV d => ordinary_sweepGood h1 hV d) h2.1 h2.2.1 false
  have ht := P211.walls_all (q := TerminalOff) (measurable_terminalOff h1.1)
    (fun _ hV d => ordinary_terminalOff h3 hV d) h2.1 h2.2.1 false
  filter_upwards [hg, ht] with J hG hT W hW s hs
  exact ⟨hG W hW s hs, hT W hW s hs⟩

end CriticalFK.P215
