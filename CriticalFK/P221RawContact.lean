import CriticalFK.P221RawCover
import CriticalFK.P215NodeContact
import CriticalFK.P221RawComponents

/-! A wall meeting a raw half-layer is drawn within one further half-step. -/
noncomputable section
open Set MeasureTheory IGBlueprint
open scoped Classical
namespace CriticalFK.P221
open S10

theorem raw_drawn_in_node (R : HalfNode) (hR : RawNice R) {a : List ℕ}
    {z : ℂ} (hz : z ∈ points (sweepNode R.domain R.mean R.field a).domain)
    (hd : z ∈ rawDrawing R.domain R.mean R.field (a.length + 1)) :
    z ∈ (P211.HL (sweepNode R.domain R.mean R.field a)).trace := by
  by_contra hn
  obtain ⟨w, hw, hwD⟩ := mem_closure_iff.mp hd _
    ((sweepNode R.domain R.mean R.field a).domain.isOpen.inter
      (P211.HL (sweepNode R.domain R.mean R.field a)).closed.isClosed.isOpen_compl) ⟨hz, hn⟩
  rcases hwD with hwF | hwD
  · exact hwF.2 (R.domain.isOpen.interior_eq.symm ▸
      P214.sweepNode_domain_subset_root R.domain R.mean R.field a hw.1)
  obtain ⟨e, he, hwe⟩ := mem_iUnion₂.mp hwD
  obtain ⟨hne, hwe⟩ := mem_iUnion.mp hwe
  by_cases hlen : e.length < a.length
  · exact disjoint_left.mp (raw_earlier_layer_disjoint R.domain R.mean R.field
      (fun b hb => (hR b hb).two.A.closure) a e hne hlen) hw.1 hwe
  have hlen : e.length = a.length := by omega
  by_cases hea : e = a
  · exact hw.2 (hea ▸ hwe)
  have hdis : Disjoint (points (sweepNode R.domain R.mean R.field a).domain)
      (points (sweepNode R.domain R.mean R.field e).domain) :=
    disjoint_left.mpr fun y hya hye => hea
      (raw_address_unique R.domain R.mean R.field e a hlen y hye hya)
  exact disjoint_left.mp (hdis.closure_right (sweepNode R.domain R.mean R.field a).domain.isOpen)
    hw.1 ((hR e hne).two.A.closure hwe)

theorem raw_fullCell_drawn_next (R : HalfNode)
    (hb : Bornology.IsBounded (points R.domain)) (hR : RawNice R)
    {a : List ℕ} (hne : (points (sweepNode R.domain R.mean R.field a).domain).Nonempty)
    {V : S10.Wall} (hV : V.Valid) {t : Side} {m : ℕ}
    (hm : CellIndex (sweepNode R.domain R.mean R.field a).domain
      (P211.FF (sweepNode R.domain R.mean R.field a)) m)
    (he : V.side t = onSphere (cell (sweepNode R.domain R.mean R.field a).domain
      (P211.FF (sweepNode R.domain R.mean R.field a)) m)) {z : ℂ}
    (hzV : pt z ∈ V.loop.trace)
    (hzH : z ∈ (P211.HL (sweepNode R.domain R.mean R.field a)).trace) :
    V.loop.trace ⊆ pt '' rawDrawing R.domain R.mean R.field (a.length + 2) := by
  let N := sweepNode R.domain R.mean R.field a
  have hn : P211.Nice N := hR a hne
  have hbN := hb.subset (P214.sweepNode_domain_subset_root R.domain R.mean R.field a)
  have ht := P211.trace_of_side hV (hbN.subset (P202.cell_le' _ _ _)) he
  have hzE : z ∈ frontier (points (cell N.domain (P211.FF N) m)) := by
    rw [ht] at hzV
    exact P211.pt_mem.mp hzV
  obtain ⟨j, k, hj, hk, heq⟩ := P215.fullCell_touch_half hn hm hzE hzH
    (fun j k hj hk _ => by
      have hne' : (points (sweepNode R.domain R.mean R.field (a ++ [j] ++ [k])).domain).Nonempty := by
        rw [P214.sweepNode_append_singleton, P214.sweepNode_append_singleton]
        exact ⟨_, P211.cell_nonempty hk⟩
      have hnk := hR (a ++ [j] ++ [k]) hne'
      rw [P214.sweepNode_append_singleton, P214.sweepNode_append_singleton] at hnk
      exact hnk.rim)
  have hnej : (points (sweepNode R.domain R.mean R.field (a ++ [j])).domain).Nonempty := by
    rw [P214.sweepNode_append_singleton]
    exact ⟨_, P211.cell_nonempty hj⟩
  have hnj := hR (a ++ [j]) hnej
  have hd := halfLayer_subset_rawDrawing R.domain R.mean R.field (a ++ [j]) hnej
  simp only [List.length_append, List.length_singleton] at hd
  rw [P214.sweepNode_append_singleton] at hnj hd
  rw [ht, heq]
  exact image_mono ((P211.frontier_cell hnj.two.A.frontier k).trans hd)

theorem raw_contact_drawn {J : AuxiliaryField} (C : P211.Ctx J)
    (R : HalfNode) (hb : Bornology.IsBounded (points R.domain)) (hR : RawNice R)
    (hFC : ∀ a, (points (sweepNode R.domain R.mean R.field a).domain).Nonempty → ∀ p,
      P215.FullCells (walls p J) (sweepNode R.domain R.mean R.field a) ∨
        P215.KindCover (walls p J) (sweepNode R.domain R.mean R.field a))
    {a : List ℕ} {p : Bool} {V : S10.Wall} (hV : Occurs (walls p J) V) {z : ℂ}
    (hz : z ∈ points (sweepNode R.domain R.mean R.field a).domain)
    (hzH : z ∈ (P211.HL (sweepNode R.domain R.mean R.field a)).trace)
    (hzV : pt z ∈ V.loop.trace) :
    V.loop.trace ⊆ pt '' rawDrawing R.domain R.mean R.field (a.length + 2) := by
  have hn := hR a ⟨z, hz⟩
  rcases hFC a ⟨z, hz⟩ p with hf | hc
  · obtain ⟨t, m, hm, he⟩ := hf V hV z hz (P211.half_sub_full hn.comp hzH) hzV
    exact raw_fullCell_drawn_next R hb hR ⟨z, hz⟩ (P202.valid_of (C.val p) hV) hm he hzV hzH
  · obtain ⟨X, hX, hsub, hzX⟩ := hc z hz hzH
    have he : V.loop = X.loop := by
      by_contra hne
      exact disjoint_left.mp (P202.disj_of (C.val p) hV hX hne) hzV hzX
    rw [he]
    exact hsub.trans (image_mono ((halfLayer_subset_rawDrawing R.domain R.mean R.field a
      ⟨z, hz⟩).trans (rawDrawing_mono _ _ _ (by omega))))

end CriticalFK.P221
