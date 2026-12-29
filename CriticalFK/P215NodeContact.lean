import CriticalFK.P215FullCells

/-! Localizing contacts with a finite drawn layer. -/
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint
open scoped Classical
namespace CriticalFK.P215
open S10

theorem drawn_in_node {U : Window} {c : ℝ} {h : Fld U}
    (hg : SweepGood (rootNode U c h)) {a : List ℕ}
    (hp : (sweepNode U c h a).present = true) (hl : (sweepNode U c h a).active = true)
    {z : ℂ} (hz : z ∈ points (sweepNode U c h a).domain)
    (hd : z ∈ drawnHalfLayers U c h (a.length + 1)) :
    z ∈ (P211.HL (sweepNode U c h a)).trace := by
  by_contra hn
  obtain ⟨w, hw, hwD⟩ := mem_closure_iff.mp hd _
    ((sweepNode U c h a).domain.isOpen.inter
      (P211.HL (sweepNode U c h a)).closed.isClosed.isOpen_compl) ⟨hz, hn⟩
  rcases hwD with hwF | hwD
  · exact hwF.2 (U.isOpen.interior_eq.symm ▸ P214.sweepNode_domain_subset_root U c h a hw.1)
  obtain ⟨e, he, hwe⟩ := mem_iUnion₂.mp hwD
  obtain ⟨heL, hwe⟩ := mem_iUnion.mp hwe
  by_cases hlen : e.length < a.length
  · have hdis := node_disjoint_layer hg hp heL hlen
    rw [P211.rec', ite_eq_left (show h ∈ P211.alv U c e from heL)] at hdis
    exact disjoint_left.mp hdis hw.1 hwe
  have hlen : e.length = a.length := by omega
  by_cases hea : e = a
  · exact hw.2 (hea ▸ hwe)
  have hdis : Disjoint (points (sweepNode U c h a).domain)
      (points (sweepNode U c h e).domain) := by
    refine disjoint_left.mpr fun y hya hye => hea ?_
    exact P214.sweepNode_address_unique U c h e a hlen heL.1 hp y hye hya
  exact disjoint_left.mp (hdis.closure_right (sweepNode U c h a).domain.isOpen)
    hw.1 ((hg e heL.1 heL.2).closure hwe)

theorem fullCell_touch_half {N : HalfNode} (hn : P211.Nice N)
    {i : ℕ} (hi : CellIndex N.domain (P211.FF N) i) {z : ℂ}
    (hz : z ∈ frontier (points (cell N.domain (P211.FF N) i)))
    (hzL : z ∈ (P211.HL N).trace)
    (hr : ∀ j k, CellIndex N.domain (P211.HL N) j →
      CellIndex (P211.ch N j).domain (P211.HL (P211.ch N j)) k →
      (P211.ch (P211.ch N j) k).mean = N.mean →
        P211.Rim (P211.ch (P211.ch N j) k)) :
    ∃ j k, CellIndex N.domain (P211.HL N) j ∧
      CellIndex (P211.ch N j).domain (P211.HL (P211.ch N j)) k ∧
      cell N.domain (P211.FF N) i = (P211.ch (P211.ch N j) k).domain := by
  obtain ⟨j, k, hj, hk, hsub⟩ := P211.locate hn.comp hi
  by_cases hm : (P211.ch (P211.ch N j) k).mean = N.mean
  · obtain ⟨l, hl, he⟩ := P211.in_ret hn.comp hn.kids hj hk hm hi hsub
    have hz' : z ∈ closure (points (cell (P211.ch (P211.ch N j) k).domain
        (P211.FF (P211.ch (P211.ch N j) k)) l)) := he ▸ frontier_subset_closure hz
    exact False.elim ((P214.cell_subset N.domain (P211.HL N) j
      (P202.cell_le' _ _ _ (hr j k hj hk hm l hl hz'))).2 hzL)
  · exact ⟨j, k, hj, hk, P211.in_term hn.comp hn.kids hj hk hm hi hsub⟩

end CriticalFK.P215
