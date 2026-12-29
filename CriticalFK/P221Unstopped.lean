import CriticalFK.P221RestartedTraces
import CriticalFK.P221InternalReadouts

/-! A deterministic drawing of the raw hierarchy, including descendants
beyond the original stopping heights. This auxiliary drawing is distinguished
from S10.drawnHalfLayers; its identification with wall-depth sublevels is a
separate geometric obligation. -/
noncomputable section
open Set IGBlueprint
open scoped Classical
namespace CriticalFK.P221
open S10

def rawDrawing (U : Window) (c : ℝ) (h : Fld U) (n : ℕ) : Set ℂ :=
  closure (frontier (points U) ∪ ⋃ a : List ℕ, ⋃ (_ : a.length < n),
    ⋃ (_ : (points (sweepNode U c h a).domain).Nonempty),
      (halfLayer (sweepNode U c h a).domain (sweepNode U c h a).mean
        (sweepNode U c h a).field).trace)

theorem raw_address_unique (U : Window) (c : ℝ) (h : Fld U)
    (a b : List ℕ) (hlen : a.length = b.length) (z : ℂ)
    (ha : z ∈ points (sweepNode U c h a).domain)
    (hb : z ∈ points (sweepNode U c h b).domain) : a = b := by
  induction a using List.reverseRecOn generalizing b with
  | nil => exact (List.length_eq_zero_iff.mp hlen.symm).symm
  | append_singleton a i ih =>
    cases b using List.reverseRecOn with
    | nil => simp at hlen
    | append_singleton b j =>
      have hab : a = b := ih b (by simpa using hlen)
        (P214.sweepNode_domain_subset U c h a [i] ha)
        (P214.sweepNode_domain_subset U c h b [j] hb)
      subst b
      have hij : i = j := P202.cell_unique
        (V := (sweepNode U c h a).domain)
        (A := halfLayer (sweepNode U c h a).domain (sweepNode U c h a).mean
          (sweepNode U c h a).field) (z := z)
        (by simpa only [P214.sweepNode_append_singleton, nextHalf] using ha)
        (by simpa only [P214.sweepNode_append_singleton, nextHalf] using hb)
      exact congrArg (fun k => a ++ [k]) hij

theorem raw_earlier_layer_disjoint (U : Window) (c : ℝ) (h : Fld U)
    (hc : ∀ e, (points (sweepNode U c h e).domain).Nonempty →
      (halfLayer (sweepNode U c h e).domain (sweepNode U c h e).mean
        (sweepNode U c h e).field).trace ⊆ closure (points (sweepNode U c h e).domain))
    (a e : List ℕ) (he : (points (sweepNode U c h e).domain).Nonempty)
    (hlt : e.length < a.length) :
    Disjoint (points (sweepNode U c h a).domain)
      (halfLayer (sweepNode U c h e).domain (sweepNode U c h e).mean
        (sweepNode U c h e).field).trace := by
  obtain ⟨i, r, hir⟩ : ∃ i r, a.drop e.length = i :: r :=
    List.exists_cons_of_ne_nil (by simp [hlt])
  have hsplit : a = a.take e.length ++ (i :: r) := by
    rw [← hir]
    exact (List.take_append_drop _ _).symm
  by_cases hsame : a.take e.length = e
  · have hsplit' : a = (e ++ [i]) ++ r := by rw [hsame] at hsplit; simpa using hsplit
    have hsub : points (sweepNode U c h a).domain ⊆
        points (sweepNode U c h (e ++ [i])).domain := by
      conv_lhs => rw [hsplit']
      exact P214.sweepNode_domain_subset U c h _ _
    refine disjoint_left.mpr fun z hz hzL => ?_
    have hz' := hsub hz
    rw [P214.sweepNode_append_singleton] at hz'
    exact (P214.cell_subset _ _ _ hz').2 hzL
  · have hsub : points (sweepNode U c h a).domain ⊆
        points (sweepNode U c h (a.take e.length)).domain := by
      conv_lhs => rw [hsplit]
      exact P214.sweepNode_domain_subset U c h _ _
    have hd : Disjoint (points (sweepNode U c h a).domain)
        (points (sweepNode U c h e).domain) := disjoint_left.mpr fun z hz hz' =>
      hsame (raw_address_unique U c h _ _ (by simp [hlt.le]) z (hsub hz) hz')
    exact (hd.closure_right (sweepNode U c h a).domain.isOpen).mono_right (hc e he)

theorem raw_layer_disjoint_of_not_descendant (U : Window) (c : ℝ) (h : Fld U)
    (hc : ∀ e, (points (sweepNode U c h e).domain).Nonempty →
      (halfLayer (sweepNode U c h e).domain (sweepNode U c h e).mean
        (sweepNode U c h e).field).trace ⊆ closure (points (sweepNode U c h e).domain))
    (a e : List ℕ) (he : (points (sweepNode U c h e).domain).Nonempty)
    (hne : ¬ ∃ b, e = a ++ b) :
    Disjoint (points (sweepNode U c h a).domain)
      (halfLayer (sweepNode U c h e).domain (sweepNode U c h e).mean
        (sweepNode U c h e).field).trace := by
  by_cases hlt : e.length < a.length
  · exact raw_earlier_layer_disjoint U c h hc a e he hlt
  have hsub : points (sweepNode U c h e).domain ⊆
      points (sweepNode U c h (e.take a.length)).domain := by
    simpa only [List.take_append_drop] using
      P214.sweepNode_domain_subset U c h (e.take a.length) (e.drop a.length)
  have hd : Disjoint (points (sweepNode U c h a).domain)
      (points (sweepNode U c h e).domain) := by
    refine disjoint_left.mpr fun z hz hz' => ?_
    have hh := raw_address_unique U c h a (e.take a.length)
      (by simp [Nat.le_of_not_gt hlt]) z hz (hsub hz')
    exact hne ⟨e.drop a.length, (List.take_append_drop a.length e).symm.trans
      (congrArg (fun b => b ++ e.drop a.length) hh.symm)⟩
  exact (hd.closure_right (sweepNode U c h a).domain.isOpen).mono_right (hc e he)

/-- This identity does include odd and terminal callers. It uses the raw
drawing, not the stopped sweep. -/
theorem raw_restart_restrict (U : Window) (c : ℝ) (h : Fld U)
    (hc : ∀ e, (points (sweepNode U c h e).domain).Nonempty →
      (halfLayer (sweepNode U c h e).domain (sweepNode U c h e).mean
        (sweepNode U c h e).field).trace ⊆ closure (points (sweepNode U c h e).domain))
    (a : List ℕ) (n : ℕ) :
    let N := sweepNode U c h a
    rawDrawing N.domain N.mean N.field n ∩ points N.domain =
      rawDrawing U c h (a.length + n) ∩ points N.domain := by
  let N := sweepNode U c h a
  have hn (b : List ℕ) : restartData (sweepNode N.domain N.mean N.field b) =
      restartData (sweepNode U c h (a ++ b)) := restarted_continuation_data U c h a b
  have hd (b : List ℕ) : (sweepNode N.domain N.mean N.field b).domain =
      (sweepNode U c h (a ++ b)).domain := by
    simpa only [restartData, rootNode] using congrArg HalfNode.domain (hn b)
  have hl (b : List ℕ) :
      halfLayer (sweepNode N.domain N.mean N.field b).domain
        (sweepNode N.domain N.mean N.field b).mean (sweepNode N.domain N.mean N.field b).field =
      halfLayer (sweepNode U c h (a ++ b)).domain
        (sweepNode U c h (a ++ b)).mean (sweepNode U c h (a ++ b)).field :=
    by simpa only [restartData, rootNode] using
      congrArg (fun M : HalfNode => halfLayer M.domain M.mean M.field) (hn b)
  dsimp only
  unfold rawDrawing
  apply closure_eq_on_open N.domain.isOpen
  ext z
  constructor
  · rintro ⟨hz | hz, hzD⟩
    · exact False.elim (hz.2 (N.domain.isOpen.interior_eq.symm ▸ hzD))
    · simp only [mem_iUnion] at hz
      obtain ⟨b, hb, hpb, hzb⟩ := hz
      rw [hd b] at hpb
      rw [hl b] at hzb
      exact ⟨Or.inr (mem_iUnion.mpr ⟨a ++ b, mem_iUnion.mpr
        ⟨by simpa using Nat.add_lt_add_left hb a.length,
          mem_iUnion.mpr ⟨hpb, hzb⟩⟩⟩), hzD⟩
  · rintro ⟨hz | hz, hzD⟩
    · exact False.elim (hz.2
        (U.isOpen.interior_eq.symm ▸ P214.sweepNode_domain_subset_root U c h a hzD))
    · simp only [mem_iUnion] at hz
      obtain ⟨e, he, hpe, hze⟩ := hz
      have hdesc : ∃ b, e = a ++ b := by
        by_contra hnot
        exact (raw_layer_disjoint_of_not_descendant U c h hc a e hpe hnot).le_bot ⟨hzD, hze⟩
      obtain ⟨b, rfl⟩ := hdesc
      rw [← hd b] at hpe
      rw [← hl b] at hze
      refine ⟨Or.inr (mem_iUnion.mpr ⟨b, mem_iUnion.mpr
        ⟨?_, mem_iUnion.mpr ⟨hpe, hze⟩⟩⟩), hzD⟩
      simpa only [List.length_append, Nat.add_lt_add_iff_left] using he

theorem raw_restart_eq_rim_union (U : Window) (c : ℝ) (h : Fld U)
    (hc : ∀ e, (points (sweepNode U c h e).domain).Nonempty →
      (halfLayer (sweepNode U c h e).domain (sweepNode U c h e).mean
        (sweepNode U c h e).field).trace ⊆ closure (points (sweepNode U c h e).domain))
    (a : List ℕ) (n : ℕ) :
    let N := sweepNode U c h a
    rawDrawing N.domain N.mean N.field n =
      frontier (points N.domain) ∪
        (rawDrawing U c h (a.length + n) ∩ points N.domain) := by
  let N := sweepNode U c h a
  have hn (b : List ℕ) := restarted_continuation_data U c h a b
  have hd (b : List ℕ) : (sweepNode N.domain N.mean N.field b).domain =
      (sweepNode U c h (a ++ b)).domain := by
    simpa only [restartData, rootNode] using congrArg HalfNode.domain (hn b)
  have hl (b : List ℕ) :
      halfLayer (sweepNode N.domain N.mean N.field b).domain
        (sweepNode N.domain N.mean N.field b).mean (sweepNode N.domain N.mean N.field b).field =
      halfLayer (sweepNode U c h (a ++ b)).domain
        (sweepNode U c h (a ++ b)).mean (sweepNode U c h (a ++ b)).field :=
    by simpa only [restartData, rootNode] using
      congrArg (fun M : HalfNode => halfLayer M.domain M.mean M.field) (hn b)
  have hsub : rawDrawing N.domain N.mean N.field n ⊆ closure (points N.domain) := by
    apply closure_minimal _ isClosed_closure
    refine union_subset frontier_subset_closure (iUnion_subset fun b =>
      iUnion_subset fun _ => iUnion_subset fun hb => ?_)
    rw [hd b] at hb
    rw [hl b]
    exact (hc _ hb).trans (closure_mono (P214.sweepNode_domain_subset U c h a b))
  have hr : frontier (points N.domain) ⊆ rawDrawing N.domain N.mean N.field n :=
    subset_union_left.trans subset_closure
  have he : rawDrawing N.domain N.mean N.field n = frontier (points N.domain) ∪
      (rawDrawing N.domain N.mean N.field n ∩ points N.domain) := by
    apply Subset.antisymm
    · intro z hz
      by_cases hzD : z ∈ points N.domain
      · exact Or.inr ⟨hz, hzD⟩
      · exact Or.inl ⟨hsub hz, fun hi => hzD (interior_subset hi)⟩
    · exact union_subset hr inter_subset_left
  rw [raw_restart_restrict U c h hc a n] at he
  exact he

/-- The fresh stopping rule cannot stop before the two stages which S11
reads. Nonempty raw nodes and live stopped nodes therefore coincide there. -/
theorem rawDrawing_eq_drawn_two (U : Window) (c : ℝ) (h : Fld U)
    (hU : (points U).Nonempty)
    (hl : ∀ i, CellIndex U (halfLayer U c h) i →
      (halfLayer U c h).label i = (c - 1) * heightGap ∨
      (halfLayer U c h).label i = (c + 1) * heightGap)
    (n : ℕ) (hn : n ≤ 2) : rawDrawing U c h n = drawnHalfLayers U c h n := by
  unfold rawDrawing drawnHalfLayers
  apply congrArg closure
  congr 1
  apply iUnion_congr
  intro a
  apply iUnion_congr
  intro ha
  have he : (points (sweepNode U c h a).domain).Nonempty ↔
      (sweepNode U c h a).present = true ∧ (sweepNode U c h a).active = true := by
    match a, (show a.length < 2 by omega) with
    | [], _ => exact ⟨fun _ => ⟨rfl, rfl⟩, fun _ => hU⟩
    | [i], _ =>
      constructor
      · rintro ⟨z, hz⟩
        exact restarted_child_active U c h hl (P202.index_of_mem hz)
      · intro hp
        have hi : CellIndex U (halfLayer U c h) i :=
          (of_decide_eq_true hp.1 : _ ∧ _ ∧ _).2.2
        exact ⟨rationalPoint i, P211.cell_nonempty hi⟩
  rw [he]

theorem stageTrace_eq_raw_history (C : S11.UnroutedCaller)
    (hc : ∀ e, (points (sweepNode C.root.domain C.root.mean C.root.field e).domain).Nonempty →
      (halfLayer (sweepNode C.root.domain C.root.mean C.root.field e).domain
        (sweepNode C.root.domain C.root.mean C.root.field e).mean
        (sweepNode C.root.domain C.root.mean C.root.field e).field).trace ⊆
          closure (points (sweepNode C.root.domain C.root.mean C.root.field e).domain))
    (hC : (points C.node.domain).Nonempty)
    (hl : ∀ i, CellIndex C.node.domain (halfLayer C.node.domain C.node.mean C.node.field) i →
      (halfLayer C.node.domain C.node.mean C.node.field).label i =
        (C.node.mean - 1) * heightGap ∨
      (halfLayer C.node.domain C.node.mean C.node.field).label i =
        (C.node.mean + 1) * heightGap)
    (k : Fin 2) :
    S11.stageTrace C k = frontier (points C.node.domain) ∪
      (rawDrawing C.root.domain C.root.mean C.root.field (C.address.length + (k.val + 1)) ∩
        points C.node.domain) := by
  unfold S11.stageTrace
  rw [← rawDrawing_eq_drawn_two C.node.domain C.node.mean C.node.field hC hl
    (k.val + 1) (by omega)]
  exact raw_restart_eq_rim_union C.root.domain C.root.mean C.root.field hc C.address _

end CriticalFK.P221
