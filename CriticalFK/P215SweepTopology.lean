import CriticalFK.P215Holes
import CriticalFK.P211Sides
import MoT.S05M7B

/-! Deterministic complementary domains of a finite stopped sweep. -/
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint
open scoped Classical
namespace CriticalFK.P215
open S10

def SweepGood (N : HalfNode) : Prop := ∀ a : List ℕ,
  let M := sweepNode N.domain N.mean N.field a
  M.present = true → M.active = true →
    P211.Good M.domain (halfLayer M.domain M.mean M.field)
      (M.mean * heightGap) heightGap heightGap

def TerminalOff (N : HalfNode) : Prop := ∀ a : List ℕ,
  IsTerminal N.domain N.mean N.field a →
    Disjoint (points (sweepNode N.domain N.mean N.field a).domain)
      (fullLayer N.domain N.mean N.field).trace

variable {U : Window} {c : ℝ} {h : Fld U}

theorem sweep_good_node (hg : SweepGood (rootNode U c h)) {a : List ℕ}
    (ha : h ∈ P211.alv U c a) :
    P211.Good (P211.dom U c a h) (P211.rec' U c a h)
      (P211.men U c a h) heightGap heightGap := by
  simpa only [rootNode, P211.dom, P211.rec', P211.men, ha, ite_true] using hg a ha.1 ha.2

theorem sweep_node_dw (hg : SweepGood (rootNode U c h)) (hU : P211.DW U)
    {a : List ℕ} (ha : (sweepNode U c h a).present = true) :
    P211.DW (sweepNode U c h a).domain := by
  induction a using List.reverseRecOn with
  | nil => exact hU
  | append_singleton a i ih =>
    obtain ⟨hp, hi, hd, -⟩ := P211.present_split ha
    rw [hd]
    exact (sweep_good_node hg hp).dw
      (by simpa only [P211.dom, hp, ite_true] using (ih hp.1).2) hi

theorem drawn_contains_layer {a : List ℕ} {n : ℕ} (ha : a.length < n)
    (hp : (sweepNode U c h a).present = true) (hl : (sweepNode U c h a).active = true) :
    (halfLayer (sweepNode U c h a).domain (sweepNode U c h a).mean
      (sweepNode U c h a).field).trace ⊆ drawnHalfLayers U c h n := by
  intro z hz
  exact subset_closure (Or.inr (mem_iUnion₂.2 ⟨a, ha, mem_iUnion.2 ⟨⟨hp, hl⟩, hz⟩⟩))

theorem node_frontier_drawn (hg : SweepGood (rootNode U c h)) {a : List ℕ}
    (ha : (sweepNode U c h a).present = true) :
    frontier (points (sweepNode U c h a).domain) ⊆ drawnHalfLayers U c h a.length := by
  rcases List.eq_nil_or_concat a with rfl | ⟨b, i, rfl⟩
  · exact fun _ hz => subset_closure (Or.inl hz)
  · simp only [List.concat_eq_append] at ha ⊢
    obtain ⟨hp, hi, hd, -⟩ := P211.present_split ha
    rw [hd]
    have hf := P211.frontier_cell (sweep_good_node hg hp).frontier i
    have he : P211.rec' U c b h = halfLayer (sweepNode U c h b).domain
        (sweepNode U c h b).mean (sweepNode U c h b).field := by
      simp only [P211.rec', hp, ite_true]
    rw [he] at hf ⊢
    exact hf.trans (drawn_contains_layer (n := (b ++ [i]).length) (by simp) hp.1 hp.2)

theorem node_disjoint_layer (hg : SweepGood (rootNode U c h)) {a e : List ℕ}
    (ha : (sweepNode U c h a).present = true) (he : h ∈ P211.alv U c e)
    (hl : e.length < a.length) :
    Disjoint (points (sweepNode U c h a).domain) (P211.rec' U c e h).trace := by
  obtain ⟨i, r, hir⟩ : ∃ i r, a.drop e.length = i :: r :=
    List.exists_cons_of_ne_nil (by simp [hl])
  have hab : a = a.take e.length ++ (i :: r) := by
    rw [← hir]; exact (List.take_append_drop _ _).symm
  have hp := P211.prefix_alv (a := a.take e.length) (b := i :: r) (by simp) (hab ▸ ha)
  have hsub : points (sweepNode U c h a).domain ⊆
      points (sweepNode U c h (a.take e.length)).domain := by
    conv_lhs => rw [hab]
    exact P214.sweepNode_domain_subset U c h _ _
  by_cases heq : a.take e.length = e
  · have ha' : a = (e ++ [i]) ++ r := by rw [heq] at hab; simpa using hab
    have hpi : (sweepNode U c h (e ++ [i])).present = true := by
      rcases eq_or_ne r [] with rfl | hr
      · rw [List.append_nil] at ha'
        exact ha' ▸ ha
      · exact (P211.prefix_alv hr (ha' ▸ ha)).1
    have hsub' : points (sweepNode U c h a).domain ⊆
        points (sweepNode U c h (e ++ [i])).domain := by
      conv_lhs => rw [ha']
      exact P214.sweepNode_domain_subset U c h _ _
    have hd := (P211.present_split hpi).2.2.1
    exact disjoint_left.2 fun z hz hz' =>
      (P214.cell_subset _ _ _ (hd ▸ hsub' hz)).2 hz'
  · have hd : Disjoint (points (sweepNode U c h a).domain)
        (points (sweepNode U c h e).domain) := by
      refine disjoint_left.2 fun z hz hz' => heq ?_
      exact P214.sweepNode_address_unique U c h _ _ (by simp [hl.le]) hp.1 he.1
        z (hsub hz) hz'
    apply (hd.closure_right (sweepNode U c h a).domain.isOpen).mono_right
    simpa only [P211.dom, he, ite_true] using (sweep_good_node hg he).closure

theorem node_disjoint_drawn (hg : SweepGood (rootNode U c h)) {a : List ℕ}
    (ha : (sweepNode U c h a).present = true) :
    Disjoint (points (sweepNode U c h a).domain) (drawnHalfLayers U c h a.length) := by
  apply Disjoint.closure_right _ (sweepNode U c h a).domain.isOpen
  refine disjoint_union_right.2 ⟨?_, disjoint_iUnion_right.2 fun e =>
    disjoint_iUnion_right.2 fun hel => disjoint_iUnion_right.2 fun he => ?_⟩
  · refine disjoint_left.2 fun z hz hf => hf.2 ?_
    exact U.isOpen.interior_eq.symm ▸ P214.sweepNode_domain_subset_root U c h a hz
  · have hd := node_disjoint_layer hg ha he hel
    rw [P211.rec', ite_eq_left (show h ∈ P211.alv U c e from he)] at hd
    exact disjoint_left.2 fun z hz hz' => disjoint_left.mp hd hz hz'

theorem active_of_off_drawn (ht : TerminalOff (rootNode U c h)) {z : ℂ}
    (hzU : z ∈ points U) (hzF : z ∈ (fullLayer U c h).trace) (n : ℕ)
    (hz : z ∉ drawnHalfLayers U c h n) :
    ∃ a : List ℕ, a.length = n ∧ (sweepNode U c h a).present = true ∧
      (sweepNode U c h a).active = true ∧ z ∈ points (sweepNode U c h a).domain := by
  induction n with
  | zero => exact ⟨[], rfl, rfl, rfl, hzU⟩
  | succ n ih =>
    obtain ⟨a, hal, hp, hl, hzA⟩ := ih fun hx => hz (drawnHalfLayers_mono _ _ _ (Nat.le_succ n) hx)
    have hzL : z ∉ (halfLayer (sweepNode U c h a).domain (sweepNode U c h a).mean
        (sweepNode U c h a).field).trace := fun hx =>
      hz (drawn_contains_layer (by omega) hp hl hx)
    obtain ⟨i, hi⟩ := P202.exists_cell ⟨hzA, hzL⟩
    have hci := P202.index_of_mem hi
    have hpi : (sweepNode U c h (a ++ [i])).present = true := by
      rw [P214.sweepNode_append_singleton]
      exact decide_eq_true ⟨hp, hl, hci⟩
    have hzi : z ∈ points (sweepNode U c h (a ++ [i])).domain := by
      rw [P214.sweepNode_append_singleton]; exact hi
    refine ⟨a ++ [i], by simp [hal], hpi, ?_, hzi⟩
    cases he : (sweepNode U c h (a ++ [i])).active
    · exact False.elim (disjoint_left.mp (ht _ ⟨hpi, he⟩) hzi hzF)
    · rfl

theorem dw_frontier_preconnected {V : Window} (hV : P211.DW V) :
    IsPreconnected (frontier (onSphere V)) := by
  have hu : ∃ f, IsUniformization f disc (onSphere V) := by
    rcases hV.1 with h | ⟨f, hf⟩
    · exact h.1
    · have hb := hV.2.union (P202.bounded_compl ⟨f, hf⟩)
      rw [union_compl_self] at hb
      exact False.elim (NormedSpace.unbounded_univ ℝ ℂ hb)
  obtain ⟨f, hf⟩ := hu
  exact MoT.S05M7.frontier_preconnected (MoT.S05M7.disc_half hf)
    (by rintro ⟨z, _, hz⟩; exact OnePoint.coe_ne_infty z hz)

end CriticalFK.P215
