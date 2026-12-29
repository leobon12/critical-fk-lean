import CriticalFK.P221InternalMeans
import CriticalFK.P215MeasNodes

/-! A measurable single-field event for the raw hierarchy. It is retained
under restart, including at an original terminal node. -/
noncomputable section
open MeasureTheory Set IGBlueprint
open scoped Classical
namespace CriticalFK.P221
open S10 S11

def NodeReads (N : HalfNode) : Prop :=
  P211.Good N.domain (halfLayer N.domain N.mean N.field)
    (N.mean * heightGap) heightGap heightGap ∧
  P211.Reads N.domain (N.mean * heightGap) N.field

def RawReads (N : HalfNode) : Prop :=
  ∀ a : List ℕ, (points (sweepNode N.domain N.mean N.field a).domain).Nonempty →
    NodeReads (sweepNode N.domain N.mean N.field a)

theorem measurableSet_rawReads {Ω : Type} [MeasurableSpace Ω]
    {V : Window} {h : Ω → Fld V} {N : Ω → HalfNode}
    (hs : TwoValuedFamilySpec twoValuedFamily) (hh : Measurable h)
    (hN : P212.MNode h N) : MeasurableSet {ω | RawReads (N ω)} := by
  unfold RawReads
  simp only [ofPred_forall]
  refine .iInter fun a => ?_
  have ha := P215.mnode_sweep hs hh hN a
  have he : MeasurableSet {ω | (points (sweepNode (N ω).domain
      (N ω).mean (N ω).field a).domain).Nonempty} := by
    simpa only [univ_inter, Set.preimage_ofPred_eq] using
      (P202.meas_hit_window isOpen_univ).preimage ha.dom
  apply P212.meas_imp he
  apply MeasurableSet.inter _ (P211.meas_reads hh ha)
  exact P211.meas_good.preimage ((ha.dom.prodMk (ha.layer hs hh)).prodMk
    ((ha.mean.mul_const _).prodMk (measurable_const.prodMk measurable_const)))

theorem ae_rawReads {U : Window} (hs : TwoValuedFamilySpec twoValuedFamily)
    (hU : P211.DW U) (hne : (points U).Nonempty) (c : ℝ) :
    ∀ᵐ h ∂gffLaw U (fun _ => c * heightGap), RawReads (rootNode U c h) := by
  filter_upwards [raw_nodes_good (c := c) hs hU hne, raw_nodes_read (c := c) hs hU hne]
    with h hg hr a ha
  exact ⟨(hg a ha).2, hr a ha⟩

theorem rawReads_restart {N : HalfNode} (hN : RawReads N) (a : List ℕ) :
    RawReads (sweepNode N.domain N.mean N.field a) := by
  intro b hb
  let M := sweepNode N.domain N.mean N.field a
  let L := sweepNode M.domain M.mean M.field b
  let R := sweepNode N.domain N.mean N.field (a ++ b)
  have he : restartData L = restartData R :=
    restarted_continuation_data N.domain N.mean N.field a b
  have hd : L.domain = R.domain := by
    simpa only [restartData, rootNode] using congrArg HalfNode.domain he
  have hnr : NodeReads R := hN (a ++ b) (hd ▸ hb)
  have hm : NodeReads L = NodeReads R := by
    simpa only [NodeReads, restartData, rootNode] using congrArg NodeReads he
  exact hm.symm ▸ hnr

theorem rawReads_domains {N : HalfNode} (hN : RawReads N) (hD : P211.DW N.domain)
    (a : List ℕ) (ha : (points (sweepNode N.domain N.mean N.field a).domain).Nonempty) :
    P211.DW (sweepNode N.domain N.mean N.field a).domain := by
  induction a using List.reverseRecOn with
  | nil => exact hD
  | append_singleton a i ih =>
    have hpar : (points (sweepNode N.domain N.mean N.field a).domain).Nonempty :=
      ha.mono (P214.sweepNode_domain_subset N.domain N.mean N.field a [i])
    have hi : CellIndex (sweepNode N.domain N.mean N.field a).domain
        (halfLayer (sweepNode N.domain N.mean N.field a).domain
          (sweepNode N.domain N.mean N.field a).mean
          (sweepNode N.domain N.mean N.field a).field) i := by
      obtain ⟨x, hx⟩ := ha
      rw [P214.sweepNode_append_singleton] at hx
      exact P202.index_of_mem hx
    rw [P214.sweepNode_append_singleton]
    exact (hN a hpar).1.dw (ih hpar).2 hi

theorem stageMeanReadable_of_rawReads (C : UnroutedCaller)
    (hN : RawReads C.node) (hD : P211.DW C.node.domain)
    (hconn : IsPreconnected (points C.node.domain)) : StageMeanReadable C := by
  intro k x hx
  exact stage_component_reader C hconn
    (fun a ha => ⟨rawReads_domains hN hD a ha, (hN a ha).1⟩)
    (fun a ha => (hN a ha).2) k hx

end CriticalFK.P221
