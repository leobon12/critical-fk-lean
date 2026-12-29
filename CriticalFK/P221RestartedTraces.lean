import CriticalFK.P221SweepComponents
import CriticalFK.P221Stages

/-! Exact restart identities at live returns. The original stopping height
must equal the node's mean; this premise excludes an unjustified use at odd
or terminal callers. -/
noncomputable section
open Set IGBlueprint
open scoped Classical
namespace CriticalFK.P221
open S10 S11

theorem node_layer_disjoint_of_not_descendant
    (U : Window) (c : ℝ) (h : Fld U)
    (hc : ∀ e, (sweepNode U c h e).present = true →
      (sweepNode U c h e).active = true →
      (halfLayer (sweepNode U c h e).domain (sweepNode U c h e).mean
        (sweepNode U c h e).field).trace ⊆ closure (points (sweepNode U c h e).domain))
    (a e : List ℕ) (hp : (sweepNode U c h a).present = true)
    (he : (sweepNode U c h e).present = true)
    (ha : (sweepNode U c h e).active = true)
    (hne : ¬ ∃ b, e = a ++ b) :
    Disjoint (points (sweepNode U c h a).domain)
      (halfLayer (sweepNode U c h e).domain (sweepNode U c h e).mean
        (sweepNode U c h e).field).trace := by
  by_cases hlt : e.length < a.length
  · apply (node_disjoint_drawn U c h hc a hp).mono_right
    exact (P214.halfLayer_subset_drawn U c h e he ha).trans
      (P215.drawnHalfLayers_mono U c h (by omega))
  have hlen : (e.take a.length).length = a.length := by simp [Nat.le_of_not_gt hlt]
  have hep : (sweepNode U c h (e.take a.length)).present = true := by
    by_cases hn : e.drop a.length = []
    · have hh : e.take a.length = e := by
        simpa [hn] using List.take_append_drop a.length e
      rwa [hh]
    · exact (P211.prefix_alv hn (by rwa [List.take_append_drop])).1
  have hsub : points (sweepNode U c h e).domain ⊆
      points (sweepNode U c h (e.take a.length)).domain := by
    simpa only [List.take_append_drop] using
      P214.sweepNode_domain_subset U c h (e.take a.length) (e.drop a.length)
  have hd : Disjoint (points (sweepNode U c h a).domain)
      (points (sweepNode U c h e).domain) := by
    apply disjoint_left.mpr
    intro z hza hze
    have hh := P214.sweepNode_address_unique U c h a (e.take a.length)
      hlen.symm hp hep z hza (hsub hze)
    exact hne ⟨e.drop a.length, (List.take_append_drop a.length e).symm.trans
      (congrArg (fun b => b ++ e.drop a.length) hh.symm)⟩
  exact (hd.closure_right (sweepNode U c h a).domain.isOpen).mono_right (hc e he ha)

/-- The whole restarted drawn history, restricted to the return domain,
is the restriction of the original drawn history with its time translated. -/
theorem restarted_drawn_restrict (U : Window) (c : ℝ) (h : Fld U)
    (hc : ∀ e, (sweepNode U c h e).present = true →
      (sweepNode U c h e).active = true →
      (halfLayer (sweepNode U c h e).domain (sweepNode U c h e).mean
        (sweepNode U c h e).field).trace ⊆ closure (points (sweepNode U c h e).domain))
    (a : List ℕ) (hp : (sweepNode U c h a).present = true)
    (ha : (sweepNode U c h a).active = true)
    (hm : (sweepNode U c h a).mean = c) (n : ℕ) :
    let N := sweepNode U c h a
    drawnHalfLayers N.domain N.mean N.field n ∩ points N.domain =
      drawnHalfLayers U c h (a.length + n) ∩ points N.domain := by
  let N := sweepNode U c h a
  have hn (b : List ℕ) : sweepNode N.domain N.mean N.field b =
      sweepNode U c h (a ++ b) := restarted_continuation U c h a b hp ha hm
  dsimp only
  unfold drawnHalfLayers
  apply closure_eq_on_open N.domain.isOpen
  ext z
  constructor
  · rintro ⟨hz | hz, hzD⟩
    · exact False.elim (hz.2 (N.domain.isOpen.interior_eq.symm ▸ hzD))
    · simp only [mem_iUnion] at hz
      obtain ⟨b, hb, hpb, hzb⟩ := hz
      rw [hn b] at hpb hzb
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
        exact (node_layer_disjoint_of_not_descendant U c h hc a e hp
          hpe.1 hpe.2 hnot).le_bot ⟨hzD, hze⟩
      obtain ⟨b, rfl⟩ := hdesc
      rw [← hn b] at hpe hze
      refine ⟨Or.inr (mem_iUnion.mpr ⟨b, mem_iUnion.mpr
        ⟨?_, mem_iUnion.mpr ⟨hpe, hze⟩⟩⟩), hzD⟩
      simpa only [List.length_append, Nat.add_lt_add_iff_left] using he

/-- The full closed restart drawing is recovered by adjoining the true rim.
This includes both actual S11 stages when the caller is a live return. -/
theorem restarted_drawn_eq_rim_union (U : Window) (c : ℝ) (h : Fld U)
    (hc : ∀ e, (sweepNode U c h e).present = true →
      (sweepNode U c h e).active = true →
      (halfLayer (sweepNode U c h e).domain (sweepNode U c h e).mean
        (sweepNode U c h e).field).trace ⊆ closure (points (sweepNode U c h e).domain))
    (a : List ℕ) (hp : (sweepNode U c h a).present = true)
    (ha : (sweepNode U c h a).active = true)
    (hm : (sweepNode U c h a).mean = c) (n : ℕ) :
    let N := sweepNode U c h a
    drawnHalfLayers N.domain N.mean N.field n =
      frontier (points N.domain) ∪
        (drawnHalfLayers U c h (a.length + n) ∩ points N.domain) := by
  let N := sweepNode U c h a
  have hn (b : List ℕ) : sweepNode N.domain N.mean N.field b =
      sweepNode U c h (a ++ b) := restarted_continuation U c h a b hp ha hm
  have hsub : drawnHalfLayers N.domain N.mean N.field n ⊆ closure (points N.domain) := by
    apply closure_minimal _ isClosed_closure
    refine union_subset frontier_subset_closure (iUnion_subset fun b =>
      iUnion_subset fun _ => iUnion_subset fun hb => ?_)
    rw [hn b] at hb ⊢
    exact (hc _ hb.1 hb.2).trans (closure_mono
      (P214.sweepNode_domain_subset U c h a b))
  have hr : frontier (points N.domain) ⊆ drawnHalfLayers N.domain N.mean N.field n :=
    subset_union_left.trans subset_closure
  have he : drawnHalfLayers N.domain N.mean N.field n =
      frontier (points N.domain) ∪
        (drawnHalfLayers N.domain N.mean N.field n ∩ points N.domain) := by
    apply Subset.antisymm
    · intro z hz
      by_cases hzD : z ∈ points N.domain
      · exact Or.inr ⟨hz, hzD⟩
      · exact Or.inl ⟨hsub hz, fun hi => hzD (interior_subset hi)⟩
    · exact union_subset hr inter_subset_left
  rw [restarted_drawn_restrict U c h hc a hp ha hm n] at he
  exact he

end CriticalFK.P221
