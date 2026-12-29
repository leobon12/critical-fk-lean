import CriticalFK.P475Survive
import CriticalFK.P38NodeMeasurable
import CriticalFK.P618Loop

/-! P1724, part 1 (deterministic): **the nesting tree in a piece of the disk is a part of the nesting tree of the disk.** The window of a positive piece
is a cell of the first layer, so its tree is the subtree at this cell; the cells of the layer in a negative piece are cells of the first layer. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1724
open S44 (cutConst)
open S10 (CellIndex)
open S43 (nodeState nodeLayer ActiveNode)
open P475 (Cells tv wimg Kd cells_eq cells_ne cells_le wimg_pts)

theorem state_append (U : Window) (c : ℝ) (h : Fld U) (s t : List ℕ) : nodeState U c h (s ++ t) =
    nodeState (nodeState U c h t).1 (nodeState U c h t).2 (restrictField (nodeState U c h t).1 h) s := by
  have h0 := P38.nodeState_append U c h s t
  rw [← P38.s43_nodeState, ← P38.s43_nodeState, ← P38.s43_nodeState] at h0
  exact h0

theorem active_append (U : Window) (c : ℝ) (h : Fld U) (s t : List ℕ) : ActiveNode U c h (s ++ t) ↔ ActiveNode U c h t ∧
    ActiveNode (nodeState U c h t).1 (nodeState U c h t).2 (restrictField (nodeState U c h t).1 h) s := by
  have h0 := P38.activeNode_append U c h s t
  rw [← P38.s43_nodeState, ← P38.s43_activeNode, ← P38.s43_activeNode, ← P38.s43_activeNode] at h0
  exact h0

/-- The subtree at a vertex, with a name for its window and its constant. -/
theorem sub_tree {U W : Window} {c b : ℝ} {h : Fld U} {s : List ℕ} (e1 : (nodeState U c h s).1 = W) (e2 : (nodeState U c h s).2 = b)
    (ha : ActiveNode U c h s) (t : List ℕ) : (ActiveNode U c h (t ++ s) ↔ ActiveNode W b (restrictField W h) t) ∧
      nodeState U c h (t ++ s) = nodeState W b (restrictField W h) t := by
  subst e1 e2
  exact ⟨(active_append U c h t s).trans (and_iff_right ha), state_append U c h t s⟩

theorem layer_nil (U : Window) (c : ℝ) (h : Fld U) : nodeLayer U c h [] = tv U c h := by
  show S10.twoValued U c _ _ (restrictField U h) = _
  rw [IGBlueprint.Lib.N21_2.restrictField_self]

/-- The vertices of the first generation are the cells of the first layer. -/
theorem first_cell {U : Window} {c : ℝ} {h : Fld U} {q : Set ℂ × ℝ} : q ∈ Cells U (tv U c h) ↔
    ∃ m, ActiveNode U c h [m] ∧ q = (points (nodeState U c h [m]).1, (nodeState U c h [m]).2) := by
  have e : ∀ m, (ActiveNode U c h [m] ↔ CellIndex U (tv U c h) m) ∧
      nodeState U c h [m] = (S10.cell U (tv U c h) m, (tv U c h).label m) := fun m => by
    constructor
    · show (True ∧ CellIndex U (nodeLayer U c h []) m) ↔ _
      rw [layer_nil, true_and]
    · show (S10.cell U (nodeLayer U c h []) m, (nodeLayer U c h []).label m) = _
      rw [layer_nil]
  constructor
  · rintro ⟨m, hm, rfl⟩
    exact ⟨m, (e m).1.2 hm, by rw [(e m).2]⟩
  · rintro ⟨m, hm, rfl⟩
    exact ⟨m, (e m).1.1 hm, by rw [(e m).2]⟩

/-- Two cells of the first layers of two windows with the same points and label have the same subtrees. -/
theorem same_tree {U W : Window} (hW : points W ⊆ points U) {c b : ℝ} {J : Fld U} {m k : ℕ} (hm : ActiveNode U c J [m])
    (hk : ActiveNode W b (restrictField W J) [k])
    (e : (points (nodeState U c J [m]).1, (nodeState U c J [m]).2) =
      (points (nodeState W b (restrictField W J) [k]).1, (nodeState W b (restrictField W J) [k]).2)) (r : List ℕ) :
    (ActiveNode U c J (r ++ [m]) ↔ ActiveNode W b (restrictField W J) (r ++ [k])) ∧
      nodeState U c J (r ++ [m]) = nodeState W b (restrictField W J) (r ++ [k]) := by
  have e1 : (nodeState U c J [m]).1 = (nodeState W b (restrictField W J) [k]).1 := TopologicalSpace.Opens.ext (congrArg Prod.fst e)
  have e2 : (nodeState U c J [m]).2 = (nodeState W b (restrictField W J) [k]).2 := (Prod.ext_iff.1 e).2
  obtain ⟨a1, a2⟩ := sub_tree e1 e2 hm r
  obtain ⟨b1, b2⟩ := sub_tree rfl rfl hk r
  have hle : points (nodeState W b (restrictField W J) [k]).1 ⊆ points W := by
    rw [P38.s43_nodeState]; exact P38.node_domain_subset_root W b _ [k]
  rw [P202.restrict_restrict hW hle] at b1 b2
  exact ⟨a1.trans b1.symm, a2.trans b2.symm⟩

variable {b : ℝ} {e : S07.CriticalBranch} {J : Fld dWin} {n : ℕ} {ch : S05.PinchDisk S05.D}

theorem const_neg (hp : ch.positive = false) : cutConst b ch = b := by
  unfold cutConst; rw [ite_eq_right (by rw [hp]; decide)]

theorem pts_le (K : Kd b e J) (hc : e.exploration.offspring n = some ch) : points (wimg ch.chart) ⊆ points dWin := P475.wimg_le (K.conf n ch hc)

/-- **A positive piece is a vertex of the first generation.** -/
theorem pos_vertex (K : Kd b e J) (hc : e.exploration.offspring n = some ch) (hp : ch.positive = true) :
    ∃ m, ActiveNode dWin b J [m] ∧ (nodeState dWin b J [m]).1 = wimg ch.chart ∧ (nodeState dWin b J [m]).2 = cutConst b ch := by
  obtain ⟨m, hm, h⟩ := first_cell.1 (K.pos n ch hc hp)
  exact ⟨m, hm, TopologicalSpace.Opens.ext ((congrArg Prod.fst h).symm.trans (wimg_pts (K.conf n ch hc)).symm), (congrArg Prod.snd h).symm⟩

/-- The cells of the first layer in a negative piece. -/
theorem neg_cells (K : Kd b e J) (hc : e.exploration.offspring n = some ch) (hp : ch.positive = false) :
    Cells (wimg ch.chart) (tv (wimg ch.chart) (cutConst b ch) (restrictField (wimg ch.chart) J)) =
      {q ∈ Cells dWin (tv dWin b J) | q.1 ⊆ points (wimg ch.chart)} := by
  rw [const_neg hp]; exact (K.neg n ch hc hp).cells

theorem snoc_of {s : List ℕ} (h : s ≠ []) : ∃ r m, s = r ++ [m] := (List.eq_nil_or_concat' s).resolve_left h

/-- **Every vertex in a piece is a vertex of the disk.** -/
theorem up (K : Kd b e J) (hc : e.exploration.offspring n = some ch) {t : List ℕ} (ht : t ≠ [])
    (ha : ActiveNode (wimg ch.chart) (cutConst b ch) (restrictField (wimg ch.chart) J) t) :
    ∃ s, s ≠ [] ∧ ActiveNode dWin b J s ∧
      nodeState dWin b J s = nodeState (wimg ch.chart) (cutConst b ch) (restrictField (wimg ch.chart) J) t := by
  cases hp : ch.positive with
  | true =>
    obtain ⟨m, hm, e1, e2⟩ := pos_vertex K hc hp
    obtain ⟨h1, h2⟩ := sub_tree e1 e2 hm t
    exact ⟨t ++ [m], by simp, h1.2 ha, h2⟩
  | false =>
    obtain ⟨r, k, rfl⟩ := snoc_of ht
    have hk := ((active_append _ _ _ r [k]).1 ha).1
    have hq := first_cell.2 ⟨k, hk, rfl⟩
    rw [neg_cells K hc hp] at hq
    obtain ⟨m, hm, h⟩ := first_cell.1 hq.1
    obtain ⟨h1, h2⟩ := same_tree (pts_le K hc) hm hk h.symm r
    exact ⟨r ++ [m], by simp, h1.2 ha, h2⟩

/-- **Every vertex of the disk** is a positive piece or a vertex in a piece. -/
theorem down (K : Kd b e J) {s : List ℕ} (hs : s ≠ []) (ha : ActiveNode dWin b J s) :
    ∃ n ch, e.exploration.offspring n = some ch ∧ ((ch.positive = true ∧ (nodeState dWin b J s).1 = wimg ch.chart) ∨
      ∃ t, t ≠ [] ∧ ActiveNode (wimg ch.chart) (cutConst b ch) (restrictField (wimg ch.chart) J) t ∧
        nodeState dWin b J s = nodeState (wimg ch.chart) (cutConst b ch) (restrictField (wimg ch.chart) J) t) := by
  obtain ⟨r, m, rfl⟩ := snoc_of hs
  have hm := ((active_append _ _ _ r [m]).1 ha).1
  have hq := first_cell.2 ⟨m, hm, rfl⟩
  obtain ⟨n, ch, hc, hsub⟩ := K.all _ hq
  refine ⟨n, ch, hc, ?_⟩
  cases hp : ch.positive with
  | true =>
    obtain ⟨a, ha'⟩ := cells_ne hq
    have h := cells_eq hq (K.pos n ch hc hp) ⟨a, ha', hsub ha'⟩
    have e1 : (nodeState dWin b J [m]).1 = wimg ch.chart :=
      TopologicalSpace.Opens.ext ((congrArg Prod.fst h).trans (wimg_pts (K.conf n ch hc)).symm)
    by_cases hr : r = []
    · subst hr; exact Or.inl ⟨rfl, e1⟩
    · obtain ⟨h1, h2⟩ := sub_tree e1 (Prod.ext_iff.1 h).2 hm r
      exact Or.inr ⟨r, hr, h1.1 ha, h2⟩
  | false =>
    right
    have hq' := hq
    have h3 := (neg_cells K hc hp).ge ⟨hq, by rw [wimg_pts (K.conf n ch hc)]; exact hsub⟩
    obtain ⟨k, hk, h⟩ := first_cell.1 h3
    obtain ⟨h1, h2⟩ := same_tree (pts_le K hc) hm hk h r
    exact ⟨r ++ [k], by simp, h1.1 ha, h2⟩

/-! ## Loops along the boundaries of the windows -/

/-- The windows of the vertices are bounded. -/
theorem node_bdd (c : ℝ) (J : Fld dWin) (s : List ℕ) : Bornology.IsBounded (points (nodeState dWin c J s).1) := by
  rw [P38.s43_nodeState]; exact P38.node_domain_bounded P465.bd c J s

/-- The windows of the vertices are connected. -/
theorem node_conn {U : Window} {c : ℝ} {h : Fld U} {s : List ℕ} (hs : s ≠ []) (ha : ActiveNode U c h s) :
    IsConnected (points (nodeState U c h s).1) := by
  cases s with
  | nil => exact absurd rfl hs
  | cons n s =>
    have hq : (points (nodeState U c h (n :: s)).1, (nodeState U c h (n :: s)).2) ∈ Cells (nodeState U c h s).1 (nodeLayer U c h s) :=
      ⟨n, ha.2, rfl⟩
    obtain ⟨z, hz, e⟩ := P475.cells_iff.1 hq
    rw [show points (nodeState U c h (n :: s)).1 = _ from congrArg Prod.fst e]
    exact isConnected_connectedComponentIn_iff.2 hz

theorem trace_of {η : ST3.Loop} {W : Window} (hb : Bornology.IsBounded (points W)) (ht : η.trace = frontier (onSphere W)) :
    η.trace = OnePoint.some '' frontier (points W) := by rw [ht, P38.frontier_onSphere_of_bounded hb]; rfl

end CriticalFK.P1724
