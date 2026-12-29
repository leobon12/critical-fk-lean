import CriticalFK.P221Unstopped
import CriticalFK.P221Domains

/-! Component identities for the unstopped drawing. They apply beyond
terminal nodes and thus to all fresh caller readouts used by S11. -/
noncomputable section
open Set IGBlueprint
open scoped Classical
namespace CriticalFK.P221
open S10

theorem rawDrawing_mono (U : Window) (c : ℝ) (h : Fld U) :
    Monotone (rawDrawing U c h) := by
  intro m n hmn
  apply closure_mono
  apply union_subset_union_right
  refine iUnion_subset fun a => iUnion_subset fun ha => iUnion_subset fun hp => ?_
  exact subset_iUnion_of_subset a (subset_iUnion_of_subset (ha.trans_le hmn)
    (subset_iUnion_of_subset hp Subset.rfl))

theorem halfLayer_subset_rawDrawing (U : Window) (c : ℝ) (h : Fld U)
    (a : List ℕ) (ha : (points (sweepNode U c h a).domain).Nonempty) :
    (halfLayer (sweepNode U c h a).domain (sweepNode U c h a).mean
      (sweepNode U c h a).field).trace ⊆ rawDrawing U c h (a.length + 1) := by
  intro z hz
  apply subset_closure
  exact Or.inr (mem_iUnion.mpr ⟨a, mem_iUnion.mpr
    ⟨Nat.lt_succ_self _, mem_iUnion.mpr ⟨ha, hz⟩⟩⟩)

theorem raw_node_disjoint_drawing (U : Window) (c : ℝ) (h : Fld U)
    (hc : ∀ e, (points (sweepNode U c h e).domain).Nonempty →
      (halfLayer (sweepNode U c h e).domain (sweepNode U c h e).mean
        (sweepNode U c h e).field).trace ⊆ closure (points (sweepNode U c h e).domain))
    (a : List ℕ) :
    Disjoint (points (sweepNode U c h a).domain) (rawDrawing U c h a.length) := by
  unfold rawDrawing
  apply Disjoint.closure_right _ (sweepNode U c h a).domain.isOpen
  apply disjoint_union_right.mpr
  constructor
  · apply disjoint_left.mpr
    intro z hz hzf
    exact hzf.2 (U.isOpen.interior_eq.symm ▸ P214.sweepNode_domain_subset_root U c h a hz)
  · apply disjoint_iUnion_right.mpr
    intro e
    apply disjoint_iUnion_right.mpr
    intro hlen
    apply disjoint_iUnion_right.mpr
    intro he
    exact raw_earlier_layer_disjoint U c h hc a e he hlen

theorem raw_node_frontier_subset_drawing (U : Window) (c : ℝ) (h : Fld U)
    (hr : ∀ e, (points (sweepNode U c h e).domain).Nonempty →
      frontier (points (sweepNode U c h e).domain) ⊆
        (halfLayer (sweepNode U c h e).domain (sweepNode U c h e).mean
          (sweepNode U c h e).field).trace)
    (a : List ℕ) (ha : (points (sweepNode U c h a).domain).Nonempty) :
    frontier (points (sweepNode U c h a).domain) ⊆ rawDrawing U c h a.length := by
  cases a using List.reverseRecOn with
  | nil => exact subset_union_left.trans subset_closure
  | append_singleton b i =>
    have hb : (points (sweepNode U c h b).domain).Nonempty :=
      ha.mono (P214.sweepNode_domain_subset U c h b [i])
    have hf := P211.frontier_cell (hr b hb) i
    intro z hz
    apply subset_closure
    apply Or.inr
    refine mem_iUnion.mpr ⟨b, mem_iUnion.mpr ⟨by simp, mem_iUnion.mpr ⟨hb, ?_⟩⟩⟩
    apply hf
    simpa only [P214.sweepNode_append_singleton, nextHalf] using hz

theorem raw_node_preconnected (U : Window) (c : ℝ) (h : Fld U)
    (hU : IsPreconnected (points U)) (a : List ℕ) :
    IsPreconnected (points (sweepNode U c h a).domain) := by
  cases a using List.reverseRecOn with
  | nil => exact hU
  | append_singleton b i =>
    simpa only [P214.sweepNode_append_singleton, nextHalf] using
      P211.cell_preconn (sweepNode U c h b).domain
        (halfLayer (sweepNode U c h b).domain (sweepNode U c h b).mean
          (sweepNode U c h b).field) i

/-- The address is recovered as a component of the global raw drawing at
its depth, including the root and descendants past a stopping height. -/
theorem raw_node_is_component (U : Window) (c : ℝ) (h : Fld U)
    (hU : IsPreconnected (points U))
    (hc : ∀ e, (points (sweepNode U c h e).domain).Nonempty →
      (halfLayer (sweepNode U c h e).domain (sweepNode U c h e).mean
        (sweepNode U c h e).field).trace ⊆ closure (points (sweepNode U c h e).domain))
    (hr : ∀ e, (points (sweepNode U c h e).domain).Nonempty →
      frontier (points (sweepNode U c h e).domain) ⊆
        (halfLayer (sweepNode U c h e).domain (sweepNode U c h e).mean
          (sweepNode U c h e).field).trace)
    (a : List ℕ) (ha : (points (sweepNode U c h a).domain).Nonempty) :
    ∃ z, z ∈ points (sweepNode U c h a).domain ∧
      points (sweepNode U c h a).domain =
        connectedComponentIn (points U \ rawDrawing U c h a.length) z := by
  let A : Layer := ⟨⟨rawDrawing U c h a.length, isClosed_closure⟩, fun _ => 0⟩
  obtain ⟨n, hn, he⟩ := P211.is_cell (V := U) (A := A) ha
    (raw_node_preconnected U c h hU a)
    (P214.sweepNode_domain_subset_root U c h a)
    (raw_node_disjoint_drawing U c h hc a)
    (raw_node_frontier_subset_drawing U c h hr a ha)
  refine ⟨rationalPoint n, ?_, ?_⟩
  · rw [he]; exact P211.cell_nonempty hn
  · rw [he, P202.cell_of_index hn]
    change connectedComponentIn (points (P202.offL U A)) (rationalPoint n) = _
    rw [P202.points_offL]
    rfl

/-- Every remaining point is in an actual raw cell at this generation;
this does not ask that the original stopped sweep still be active there. -/
theorem raw_complement_covered (U : Window) (c : ℝ) (h : Fld U) (n : ℕ) :
    ∀ z ∈ points U \ rawDrawing U c h n,
      ∃ a : List ℕ, a.length = n ∧ z ∈ points (sweepNode U c h a).domain := by
  induction n with
  | zero => exact fun z hz => ⟨[], rfl, hz.1⟩
  | succ n ih =>
    intro z hz
    obtain ⟨a, ha, hza⟩ := ih z ⟨hz.1, fun hzn =>
      hz.2 (rawDrawing_mono U c h n.le_succ hzn)⟩
    have hzL : z ∉ (halfLayer (sweepNode U c h a).domain
        (sweepNode U c h a).mean (sweepNode U c h a).field).trace := by
      intro hzL
      apply hz.2
      simpa only [ha] using halfLayer_subset_rawDrawing U c h a ⟨z, hza⟩ hzL
    obtain ⟨i, hzi⟩ := P202.exists_cell ⟨hza, hzL⟩
    refine ⟨a ++ [i], by simp [ha], ?_⟩
    simpa only [P214.sweepNode_append_singleton, nextHalf] using hzi

theorem raw_complement_eq_nodes (U : Window) (c : ℝ) (h : Fld U)
    (hc : ∀ e, (points (sweepNode U c h e).domain).Nonempty →
      (halfLayer (sweepNode U c h e).domain (sweepNode U c h e).mean
        (sweepNode U c h e).field).trace ⊆ closure (points (sweepNode U c h e).domain))
    (n : ℕ) :
    points U \ rawDrawing U c h n =
      ⋃ a : List ℕ, ⋃ (_ : a.length = n), points (sweepNode U c h a).domain := by
  ext z
  constructor
  · intro hz
    obtain ⟨a, ha, hza⟩ := raw_complement_covered U c h n z hz
    exact mem_iUnion₂.mpr ⟨a, ha, hza⟩
  · intro hz
    obtain ⟨a, ha, hza⟩ := mem_iUnion₂.mp hz
    refine ⟨P214.sweepNode_domain_subset_root U c h a hza, ?_⟩
    intro hzT
    apply (raw_node_disjoint_drawing U c h hc a).le_bot
    exact ⟨hza, ha.symm ▸ hzT⟩

end CriticalFK.P221
