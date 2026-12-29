import CriticalFK.P211Terminal
import CriticalFK.P215Graph
import CriticalFK.P221WallSublevels

/-! Present nodes are actual components of the complement of the layers
already drawn. This is a deterministic statement about the S10 recursion,
including terminal nodes at the stage when they are born. -/
noncomputable section
open Set MeasureTheory IGBlueprint
open scoped Classical
namespace CriticalFK.P221
open S10

private theorem earlier_layer_disjoint (U : Window) (c : ℝ) (h : Fld U)
    (hc : ∀ e, (sweepNode U c h e).present = true →
      (sweepNode U c h e).active = true →
      (halfLayer (sweepNode U c h e).domain (sweepNode U c h e).mean
        (sweepNode U c h e).field).trace ⊆ closure (points (sweepNode U c h e).domain))
    {a e : List ℕ} (hp : (sweepNode U c h a).present = true)
    (he : (sweepNode U c h e).present = true)
    (ha : (sweepNode U c h e).active = true) (hlen : e.length < a.length) :
    Disjoint (points (sweepNode U c h a).domain)
      (halfLayer (sweepNode U c h e).domain (sweepNode U c h e).mean
        (sweepNode U c h e).field).trace := by
  obtain ⟨j, r, hjr⟩ : ∃ j r, a.drop e.length = j :: r :=
    List.exists_cons_of_ne_nil (by simp [hlen])
  have h1 : a = a.take e.length ++ (j :: r) := by
    rw [← hjr]
    exact (List.take_append_drop _ _).symm
  have hlen' : (a.take e.length).length = e.length := by simp [hlen.le]
  have hp' := P211.prefix_alv (a := a.take e.length) (b := j :: r)
    (by simp) (h1 ▸ hp)
  by_cases heq : a.take e.length = e
  · have h2 : a = (e ++ [j]) ++ r := by rw [heq] at h1; simpa using h1
    have hsub : points (sweepNode U c h a).domain ⊆
        points (sweepNode U c h (e ++ [j])).domain := by
      conv_lhs => rw [h2]
      exact P214.sweepNode_domain_subset U c h _ _
    apply disjoint_left.mpr
    intro z hz hz'
    have hzj := hsub hz
    rw [P214.sweepNode_append_singleton] at hzj
    exact (P214.cell_subset _ _ _ hzj).2 hz'
  · have hsub : points (sweepNode U c h a).domain ⊆
        points (sweepNode U c h (a.take e.length)).domain := by
      conv_lhs => rw [h1]
      exact P214.sweepNode_domain_subset U c h _ _
    have hd : Disjoint (points (sweepNode U c h a).domain)
        (points (sweepNode U c h e).domain) := disjoint_left.mpr fun z hz hz' =>
      heq (P214.sweepNode_address_unique U c h _ _ hlen' hp'.1 he z (hsub hz) hz')
    exact (hd.closure_right (sweepNode U c h a).domain.isOpen).mono_right (hc e he ha)

theorem node_disjoint_drawn (U : Window) (c : ℝ) (h : Fld U)
    (hc : ∀ e, (sweepNode U c h e).present = true →
      (sweepNode U c h e).active = true →
      (halfLayer (sweepNode U c h e).domain (sweepNode U c h e).mean
        (sweepNode U c h e).field).trace ⊆ closure (points (sweepNode U c h e).domain))
    (a : List ℕ) (hp : (sweepNode U c h a).present = true) :
    Disjoint (points (sweepNode U c h a).domain) (drawnHalfLayers U c h a.length) := by
  unfold drawnHalfLayers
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
    exact earlier_layer_disjoint U c h hc hp he.1 he.2 hlen

theorem node_frontier_subset_drawn (U : Window) (c : ℝ) (h : Fld U)
    (hr : ∀ e, (sweepNode U c h e).present = true →
      (sweepNode U c h e).active = true →
      frontier (points (sweepNode U c h e).domain) ⊆
        (halfLayer (sweepNode U c h e).domain (sweepNode U c h e).mean
          (sweepNode U c h e).field).trace)
    (a : List ℕ) (hp : (sweepNode U c h a).present = true) :
    frontier (points (sweepNode U c h a).domain) ⊆ drawnHalfLayers U c h a.length := by
  cases a using List.reverseRecOn with
  | nil =>
    change frontier (points U) ⊆ drawnHalfLayers U c h 0
    rw [P215.drawnHalfLayers_zero]
  | append_singleton b i =>
    have hb := P214.nextHalf_present_parent c (sweepNode U c h b) i
      (P214.sweepNode_append_singleton U c h b i ▸ hp)
    have hf := P211.frontier_cell (hr b hb.1 hb.2) i
    have ht := hf.trans (P214.halfLayer_subset_drawn U c h b hb.1 hb.2)
    simpa only [P214.sweepNode_append_singleton, nextHalf, List.length_append,
      List.length_singleton] using ht

/-- No Jordan or thinness premise is needed for this component identity.
The two retained boundary/containment properties are precisely the ones
used in the proof. -/
theorem node_is_drawn_component (U : Window) (c : ℝ) (h : Fld U)
    (hc : ∀ e, (sweepNode U c h e).present = true →
      (sweepNode U c h e).active = true →
      (halfLayer (sweepNode U c h e).domain (sweepNode U c h e).mean
        (sweepNode U c h e).field).trace ⊆ closure (points (sweepNode U c h e).domain))
    (hr : ∀ e, (sweepNode U c h e).present = true →
      (sweepNode U c h e).active = true →
      frontier (points (sweepNode U c h e).domain) ⊆
        (halfLayer (sweepNode U c h e).domain (sweepNode U c h e).mean
          (sweepNode U c h e).field).trace)
    {a : List ℕ} (hne : a ≠ []) (hp : (sweepNode U c h a).present = true) :
    ∃ z, z ∈ points (sweepNode U c h a).domain ∧
      points (sweepNode U c h a).domain =
        connectedComponentIn (points U \ drawnHalfLayers U c h a.length) z := by
  obtain ⟨b, i, rfl⟩ : ∃ b i, a = b ++ [i] := by
    rcases List.eq_nil_or_concat a with he | ⟨b, i, he⟩
    · exact False.elim (hne he)
    · exact ⟨b, i, by simpa using he⟩
  obtain ⟨_, hi, hd, _⟩ := P211.present_split hp
  let A : Layer := ⟨⟨drawnHalfLayers U c h (b ++ [i]).length, isClosed_closure⟩, fun _ => 0⟩
  obtain ⟨n, hn, he⟩ := P211.is_cell (V := U) (A := A)
    (by rw [hd]; exact ⟨_, P211.cell_nonempty hi⟩)
    (by rw [hd]; exact P211.cell_preconn _ _ _)
    (P214.sweepNode_domain_subset_root U c h _)
    (node_disjoint_drawn U c h hc _ hp) (node_frontier_subset_drawn U c h hr _ hp)
  refine ⟨rationalPoint n, ?_, ?_⟩
  · rw [he]; exact P211.cell_nonempty hn
  · rw [he, P202.cell_of_index hn]
    change connectedComponentIn (points (P202.offL U A)) (rationalPoint n) = _
    rw [P202.points_offL]
    rfl

/-- Supplies both deterministic premises from the chosen two-valued family,
with the ordinary bounded-domain field law left explicit. -/
theorem node_is_drawn_component_of (hf : S10.U6_1a)
    (U : Window) (hU : IsJordanWindow U) (c : ℝ)
    (μ : Measure (Fld U)) (hμ : μ ≪ gffLaw U (fun _ => c * heightGap)) :
    ∀ᵐ h ∂μ, ∀ a : List ℕ, a ≠ [] → (sweepNode U c h a).present = true →
      ∃ z, z ∈ points (sweepNode U c h a).domain ∧
        points (sweepNode U c h a).domain =
          connectedComponentIn (points U \ drawnHalfLayers U c h a.length) z := by
  filter_upwards [hμ.ae_le (P211.nodes_good hf.1 (P211.dw_of_jordan hU) (c := c))]
    with h hh
  have hc : ∀ e, (sweepNode U c h e).present = true →
      (sweepNode U c h e).active = true →
      (halfLayer (sweepNode U c h e).domain (sweepNode U c h e).mean
        (sweepNode U c h e).field).trace ⊆ closure (points (sweepNode U c h e).domain) := by
    intro e hp ha
    have he : h ∈ P211.alv U c e := ⟨hp, ha⟩
    simpa only [P211.dom, P211.rec', ite_eq_left he] using (hh e he).2.closure
  have hr : ∀ e, (sweepNode U c h e).present = true →
      (sweepNode U c h e).active = true →
      frontier (points (sweepNode U c h e).domain) ⊆
        (halfLayer (sweepNode U c h e).domain (sweepNode U c h e).mean
          (sweepNode U c h e).field).trace := by
    intro e hp ha
    have he : h ∈ P211.alv U c e := ⟨hp, ha⟩
    simpa only [P211.dom, P211.rec', ite_eq_left he] using (hh e he).2.frontier
  exact fun _ hne hp => node_is_drawn_component U c h hc hr hne hp

/-- At an active node, the next global drawing restricts to exactly that
node's half-layer. Closure introduces no trace from a different open cell. -/
theorem next_drawn_restrict_node (U : Window) (c : ℝ) (h : Fld U)
    (hc : ∀ e, (sweepNode U c h e).present = true →
      (sweepNode U c h e).active = true →
      (halfLayer (sweepNode U c h e).domain (sweepNode U c h e).mean
        (sweepNode U c h e).field).trace ⊆ closure (points (sweepNode U c h e).domain))
    (a : List ℕ) (hp : (sweepNode U c h a).present = true)
    (ha : (sweepNode U c h a).active = true) :
    drawnHalfLayers U c h (a.length + 1) ∩ points (sweepNode U c h a).domain =
      (halfLayer (sweepNode U c h a).domain (sweepNode U c h a).mean
        (sweepNode U c h a).field).trace ∩ points (sweepNode U c h a).domain := by
  let D := points (sweepNode U c h a).domain
  let A := halfLayer (sweepNode U c h a).domain (sweepNode U c h a).mean
    (sweepNode U c h a).field
  have he : (frontier (points U) ∪
      ⋃ e : List ℕ, ⋃ (_ : e.length < a.length + 1),
        ⋃ (_ : (sweepNode U c h e).present = true ∧
          (sweepNode U c h e).active = true),
          (halfLayer (sweepNode U c h e).domain (sweepNode U c h e).mean
            (sweepNode U c h e).field).trace) ∩ D = A.trace ∩ D := by
    ext z
    constructor
    · rintro ⟨hz | hz, hzD⟩
      · exact False.elim (hz.2
          (U.isOpen.interior_eq.symm ▸ P214.sweepNode_domain_subset_root U c h a hzD))
      · simp only [mem_iUnion] at hz
        obtain ⟨e, hlen, he, hze⟩ := hz
        by_cases hlt : e.length < a.length
        · exact False.elim ((earlier_layer_disjoint U c h hc hp he.1 he.2 hlt).le_bot
            ⟨hzD, hze⟩)
        have hlen' : a.length = e.length := by omega
        by_cases hea : e = a
        · subst e; exact ⟨hze, hzD⟩
        have hd : Disjoint D (points (sweepNode U c h e).domain) :=
          disjoint_left.mpr fun y hy hy' => hea
            (P214.sweepNode_address_unique U c h _ _ hlen' hp he.1 y hy hy').symm
        exact False.elim ((hd.closure_right (sweepNode U c h a).domain.isOpen).le_bot
          ⟨hzD, hc e he.1 he.2 hze⟩)
    · rintro ⟨hz, hzD⟩
      exact ⟨Or.inr (mem_iUnion.mpr ⟨a, mem_iUnion.mpr
        ⟨by omega, mem_iUnion.mpr ⟨⟨hp, ha⟩, hz⟩⟩⟩), hzD⟩
  have hh := closure_eq_on_open (sweepNode U c h a).domain.isOpen he
  have hclosed : closure A.trace = A.trace := A.closed.isClosed.closure_eq
  rw [hclosed] at hh
  exact hh

/-- The node domain and the next global drawing recover the whole first
half-layer, including its rim, without the node's ancestor word. -/
theorem halfLayer_eq_rim_union_next_drawn (U : Window) (c : ℝ) (h : Fld U)
    (hc : ∀ e, (sweepNode U c h e).present = true →
      (sweepNode U c h e).active = true →
      (halfLayer (sweepNode U c h e).domain (sweepNode U c h e).mean
        (sweepNode U c h e).field).trace ⊆ closure (points (sweepNode U c h e).domain))
    (a : List ℕ) (hp : (sweepNode U c h a).present = true)
    (ha : (sweepNode U c h a).active = true)
    (hr : frontier (points (sweepNode U c h a).domain) ⊆
      (halfLayer (sweepNode U c h a).domain (sweepNode U c h a).mean
        (sweepNode U c h a).field).trace) :
    (halfLayer (sweepNode U c h a).domain (sweepNode U c h a).mean
      (sweepNode U c h a).field).trace =
      frontier (points (sweepNode U c h a).domain) ∪
        (drawnHalfLayers U c h (a.length + 1) ∩ points (sweepNode U c h a).domain) := by
  rw [next_drawn_restrict_node U c h hc a hp ha]
  apply Subset.antisymm
  · intro z hz
    by_cases hzd : z ∈ points (sweepNode U c h a).domain
    · exact Or.inr ⟨hz, hzd⟩
    · exact Or.inl ⟨hc a hp ha hz, fun hi => hzd (interior_subset hi)⟩
  · exact union_subset hr inter_subset_left

end CriticalFK.P221
