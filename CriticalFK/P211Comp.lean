import CriticalFK.P211Terminal
import CriticalFK.P201Window

/-! P211: the facts about one node which are used for the walls, and the deterministic consequences of the
composition identities: cells of the full layer of a return are cells of the full layer of the caller. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint LQGMetric Metric
open scoped ENNReal Classical
namespace CriticalFK.P211
open S10

/-- The half-layer and the full layer of a node. -/
abbrev HL (N : HalfNode) : Layer := halfLayer N.domain N.mean N.field
abbrev FF (N : HalfNode) : Layer := fullLayer N.domain N.mean N.field
abbrev AL (N : HalfNode) (t : ℝ) : Layer := asymmetricLayer N.domain N.mean t N.field

/-- The child of a node, without a stopping rule. -/
def ch (N : HalfNode) (i : ℕ) : HalfNode :=
  ⟨cell N.domain (HL N) i, (HL N).label i / heightGap, restrictField (cell N.domain (HL N) i) N.field, true, true⟩

/-- The layer meets the basic ball. -/
def Hit (A : Layer) (n : ℕ) : Prop := (A.trace ∩ (P201.bl n : Set ℂ)).Nonempty

def sg (b : Bool) : ℝ := if b then 1 else -1

/-- The composition of two half-steps, read on basic balls. -/
def Comp2 (N : HalfNode) : Prop := ∀ n, Hit (FF N) n ↔ (Hit (HL N) n ∨ ∃ j, CellIndex N.domain (HL N) j ∧
  (Hit (HL (ch N j)) n ∨ ∃ i, CellIndex (ch N j).domain (HL (ch N j)) i ∧ (ch (ch N j) i).mean = N.mean ∧
    Hit (FF (ch (ch N j) i)) n))

/-- The selective composition, read on basic balls. -/
def Sel (N : HalfNode) : Prop := ∀ b n, Hit (AL N (sg b)) n ↔ (Hit (HL N) n ∨
  ∃ j, CellIndex N.domain (HL N) j ∧ (ch N j).mean = N.mean + sg b ∧ Hit (FF (ch N j)) n)

/-- Both layers are good. -/
structure Two (N : HalfNode) : Prop where
  A : Good N.domain (HL N) (N.mean * heightGap) heightGap heightGap
  F : Good N.domain (FF N) (N.mean * heightGap) (2 * heightGap) (2 * heightGap)

theorem sub_of_hit {A B : Layer} (h : ∀ n, Hit A n → Hit B n) : A.trace ⊆ B.trace := by
  intro z hz
  by_contra hn
  obtain ⟨n, h1, h2⟩ := P201.exists_bl B.closed.isClosed.isOpen_compl hn
  obtain ⟨w, hw, hw'⟩ := h n ⟨z, hz, h1⟩
  exact h2 hw' hw

theorem disj_of_hit {A : Layer} {E : Set ℂ} (hE : IsOpen E) {q : ℕ → Prop} (h : ∀ n, Hit A n → q n)
    (hq : ∀ n, q n → ¬ (P201.bl n : Set ℂ) ⊆ E) : Disjoint E A.trace := by
  refine disjoint_left.2 fun z hz hzA => ?_
  obtain ⟨n, h1, h2⟩ := P201.exists_bl hE hz
  exact hq n (h n ⟨z, hzA, h1⟩) h2

theorem not_hit {A : Layer} {E : Set ℂ} (h : Disjoint E A.trace) {n : ℕ} (hn : Hit A n) :
    ¬ (P201.bl n : Set ℂ) ⊆ E := fun hs => by
  obtain ⟨w, hw, hw'⟩ := hn
  exact disjoint_left.1 h (hs hw') hw

theorem conn_in_cell {V : Window} {A : Layer} {E : Set ℂ} (hE : E.Nonempty) (hc : IsPreconnected E)
    (hEV : E ⊆ points V \ A.trace) : ∃ n, CellIndex V A n ∧ E ⊆ points (cell V A n) := by
  obtain ⟨x, hx⟩ := hE
  obtain ⟨n, hn⟩ := P202.exists_cell (hEV hx)
  have hi := P202.index_of_mem hn
  refine ⟨n, hi, ?_⟩
  rw [P202.points_cell hi] at hn ⊢
  rw [connectedComponentIn_eq hn]
  exact hc.subset_connectedComponentIn hx hEV

theorem cell_ne (V : Window) (A : Layer) {i j : ℕ} (h : i ≠ j) :
    Disjoint (points (cell V A i)) (points (cell V A j)) :=
  disjoint_left.2 fun _ h1 h2 => h (P202.cell_unique h1 h2)

section comp
variable {N : HalfNode} (hN : Two N) (hc : Comp2 N)
include hc

theorem half_sub_full : (HL N).trace ⊆ (FF N).trace := sub_of_hit fun n h => (hc n).2 (Or.inl h)

theorem child_sub_full {j : ℕ} (hj : CellIndex N.domain (HL N) j) : (HL (ch N j)).trace ⊆ (FF N).trace :=
  sub_of_hit fun n h => (hc n).2 (Or.inr ⟨j, hj, Or.inl h⟩)

theorem ret_sub_full {j i : ℕ} (hj : CellIndex N.domain (HL N) j)
    (hi : CellIndex (ch N j).domain (HL (ch N j)) i) (hm : (ch (ch N j) i).mean = N.mean) :
    (FF (ch (ch N j) i)).trace ⊆ (FF N).trace :=
  sub_of_hit fun n h => (hc n).2 (Or.inr ⟨j, hj, Or.inr ⟨i, hi, hm, h⟩⟩)

/-- What an open set must avoid. -/
theorem avoid (ht : ∀ j, CellIndex N.domain (HL N) j → Two (ch N j) ∧
      ∀ i, CellIndex (ch N j).domain (HL (ch N j)) i → (ch (ch N j) i).mean = N.mean → Two (ch (ch N j) i))
    {j i : ℕ} {E : Set ℂ} (hE : IsOpen E) (hEK : E ⊆ points (ch (ch N j) i).domain)
    (hr : (ch (ch N j) i).mean = N.mean → Disjoint E (FF (ch (ch N j) i)).trace) :
    Disjoint E (FF N).trace := by
  have h1 : points (ch (ch N j) i).domain ⊆ points (ch N j).domain \ (HL (ch N j)).trace := P214.cell_subset _ _ _
  have h2 : points (ch N j).domain ⊆ points N.domain \ (HL N).trace := P214.cell_subset _ _ _
  refine disj_of_hit hE (fun n => (hc n).1) fun n hn => ?_
  rcases hn with hn | ⟨j', hj', hn | ⟨i', hi', hm, hn⟩⟩
  · exact not_hit (disjoint_left.2 fun z hz h => (h2 (h1 (hEK hz)).1).2 h) hn
  · refine not_hit ?_ hn
    by_cases hjj : j = j'
    · subst hjj; exact disjoint_left.2 fun z hz h => (h1 (hEK hz)).2 h
    · refine (closure_disj hE ?_).mono_right (ht j' hj').1.A.closure
      exact (cell_ne N.domain (HL N) hjj).mono_left (hEK.trans (h1.trans sdiff_subset))
  · refine not_hit ?_ hn
    by_cases hjj : j = j'
    · subst hjj
      by_cases hii : i = i'
      · subst hii; exact hr hm
      · refine (closure_disj hE ?_).mono_right ((ht j hj').2 i' hi' hm).F.closure
        exact (cell_ne (ch N j).domain (HL (ch N j)) hii).mono_left hEK
    · refine (closure_disj hE ?_).mono_right ((ht j' hj').2 i' hi' hm).F.closure
      have h3 : points (ch (ch N j') i').domain ⊆ points (ch N j').domain := P202.cell_le' _ _ _
      exact ((cell_ne N.domain (HL N) hjj).mono_left (hEK.trans (h1.trans sdiff_subset))).mono_right h3

variable (ht : ∀ j, CellIndex N.domain (HL N) j → Two (ch N j) ∧
      ∀ i, CellIndex (ch N j).domain (HL (ch N j)) i → (ch (ch N j) i).mean = N.mean → Two (ch (ch N j) i))
include ht

theorem grand_sub (j i : ℕ) : points (ch (ch N j) i).domain ⊆ points N.domain :=
  Subset.trans (P202.cell_le' _ _ _) (P202.cell_le' _ _ _)

/-- A terminal cell is a cell of the full layer. -/
theorem term_cell {j i : ℕ} (hj : CellIndex N.domain (HL N) j)
    (hi : CellIndex (ch N j).domain (HL (ch N j)) i) (hm : (ch (ch N j) i).mean ≠ N.mean) :
    ∃ n, CellIndex N.domain (FF N) n ∧ (ch (ch N j) i).domain = cell N.domain (FF N) n :=
  is_cell ⟨_, cell_nonempty hi⟩ (cell_preconn _ _ _) (grand_sub hc ht j i)
    (avoid hc ht (ch (ch N j) i).domain.isOpen Subset.rfl fun h => absurd h hm)
    ((frontier_cell (ht j hj).1.A.frontier i).trans (child_sub_full hc hj))

/-- The cells of the full layer of a return. -/
theorem ret_cell {j i n : ℕ} (hj : CellIndex N.domain (HL N) j)
    (hi : CellIndex (ch N j).domain (HL (ch N j)) i) (hm : (ch (ch N j) i).mean = N.mean)
    (hn : CellIndex (ch (ch N j) i).domain (FF (ch (ch N j) i)) n) :
    ∃ m, CellIndex N.domain (FF N) m ∧
      cell (ch (ch N j) i).domain (FF (ch (ch N j) i)) n = cell N.domain (FF N) m := by
  have h1 := P214.cell_subset (ch (ch N j) i).domain (FF (ch (ch N j) i)) n
  exact is_cell ⟨_, cell_nonempty hn⟩ (cell_preconn _ _ _) ((h1.trans sdiff_subset).trans (grand_sub hc ht j i))
    (avoid hc ht (cell _ _ n).isOpen (h1.trans sdiff_subset) fun _ => disjoint_left.2 fun z hz h => (h1 hz).2 h)
    ((frontier_cell ((ht j hj).2 i hi hm).F.frontier n).trans (ret_sub_full hc hj hi hm))

omit ht in
/-- A cell of the full layer lies in a cell of the second half-layer. -/
theorem locate {m : ℕ} (hm : CellIndex N.domain (FF N) m) :
    ∃ j i, CellIndex N.domain (HL N) j ∧ CellIndex (ch N j).domain (HL (ch N j)) i ∧
      points (cell N.domain (FF N) m) ⊆ points (ch (ch N j) i).domain := by
  have h1 := P214.cell_subset N.domain (FF N) m
  obtain ⟨j, hj, h2⟩ := conn_in_cell (V := N.domain) (A := HL N) ⟨_, cell_nonempty hm⟩ (cell_preconn _ _ _)
    fun z hz => ⟨(h1 hz).1, fun h => (h1 hz).2 (half_sub_full hc h)⟩
  obtain ⟨i, hi, h3⟩ := conn_in_cell (V := (ch N j).domain) (A := HL (ch N j)) ⟨_, cell_nonempty hm⟩
    (cell_preconn _ _ _) fun z hz => ⟨h2 hz, fun h => (h1 hz).2 (child_sub_full hc hj h)⟩
  exact ⟨j, i, hj, hi, h3⟩

theorem in_term {j i m : ℕ} (hj : CellIndex N.domain (HL N) j)
    (hi : CellIndex (ch N j).domain (HL (ch N j)) i) (hne : (ch (ch N j) i).mean ≠ N.mean)
    (hm : CellIndex N.domain (FF N) m)
    (hs : points (cell N.domain (FF N) m) ⊆ points (ch (ch N j) i).domain) :
    cell N.domain (FF N) m = (ch (ch N j) i).domain := by
  obtain ⟨n, hn, he⟩ := term_cell hc ht hj hi hne
  rw [he] at hs ⊢
  rw [P202.cell_unique (cell_nonempty hm) (hs (cell_nonempty hm))]

/-- A cell of the full layer inside a return is a cell of the full layer of the return. -/
theorem in_ret {j i m : ℕ} (hj : CellIndex N.domain (HL N) j)
    (hi : CellIndex (ch N j).domain (HL (ch N j)) i) (he : (ch (ch N j) i).mean = N.mean)
    (hm : CellIndex N.domain (FF N) m)
    (hs : points (cell N.domain (FF N) m) ⊆ points (ch (ch N j) i).domain) :
    ∃ n, CellIndex (ch (ch N j) i).domain (FF (ch (ch N j) i)) n ∧
      cell N.domain (FF N) m = cell (ch (ch N j) i).domain (FF (ch (ch N j) i)) n := by
  have h1 := P214.cell_subset N.domain (FF N) m
  obtain ⟨n, hn, h2⟩ := conn_in_cell (V := (ch (ch N j) i).domain) (A := FF (ch (ch N j) i))
    ⟨_, cell_nonempty hm⟩ (cell_preconn _ _ _)
    fun z hz => ⟨hs hz, fun h => (h1 hz).2 (ret_sub_full hc hj hi he h)⟩
  obtain ⟨m', hm', he'⟩ := ret_cell hc ht hj hi he hn
  refine ⟨n, hn, ?_⟩
  rw [he'] at h2 ⊢
  rw [P202.cell_unique (cell_nonempty hm) (h2 (cell_nonempty hm))]
end comp

section sel
variable {N : HalfNode} (hc : Sel N) (ht : ∀ j, CellIndex N.domain (HL N) j → Two (ch N j))
include hc ht

theorem sel_avoid {b : Bool} {j : ℕ} {E : Set ℂ} (hE : IsOpen E) (hEK : E ⊆ points (ch N j).domain)
    (hr : (ch N j).mean = N.mean + sg b → Disjoint E (FF (ch N j)).trace) : Disjoint E (AL N (sg b)).trace := by
  have h2 : points (ch N j).domain ⊆ points N.domain \ (HL N).trace := P214.cell_subset _ _ _
  refine disj_of_hit hE (fun n => (hc b n).1) fun n hn => ?_
  rcases hn with hn | ⟨j', hj', hm, hn⟩
  · exact not_hit (disjoint_left.2 fun z hz h => (h2 (hEK hz)).2 h) hn
  · refine not_hit ?_ hn
    by_cases hjj : j = j'
    · subst hjj; exact hr hm
    · exact (closure_disj hE ((cell_ne N.domain (HL N) hjj).mono_left hEK)).mono_right (ht j' hj').F.closure

theorem sel_low (hN : Two N) {b : Bool} {j : ℕ} (hj : CellIndex N.domain (HL N) j)
    (hm : (ch N j).mean ≠ N.mean + sg b) :
    ∃ n, CellIndex N.domain (AL N (sg b)) n ∧ (ch N j).domain = cell N.domain (AL N (sg b)) n :=
  is_cell ⟨_, cell_nonempty hj⟩ (cell_preconn _ _ _) (P202.cell_le' _ _ _)
    (sel_avoid hc ht (ch N j).domain.isOpen Subset.rfl fun h => absurd h hm)
    ((frontier_cell hN.A.frontier j).trans (sub_of_hit fun n h => (hc b n).2 (Or.inl h)))

theorem sel_high {b : Bool} {j n : ℕ} (hj : CellIndex N.domain (HL N) j) (hm : (ch N j).mean = N.mean + sg b)
    (hn : CellIndex (ch N j).domain (FF (ch N j)) n) :
    ∃ m, CellIndex N.domain (AL N (sg b)) m ∧
      cell (ch N j).domain (FF (ch N j)) n = cell N.domain (AL N (sg b)) m := by
  have h1 := P214.cell_subset (ch N j).domain (FF (ch N j)) n
  exact is_cell ⟨_, cell_nonempty hn⟩ (cell_preconn _ _ _) ((h1.trans sdiff_subset).trans (P202.cell_le' _ _ _))
    (sel_avoid hc ht (cell _ _ n).isOpen (h1.trans sdiff_subset) fun _ => disjoint_left.2 fun z hz h => (h1 hz).2 h)
    ((frontier_cell (ht j hj).F.frontier n).trans (sub_of_hit fun n h => (hc b n).2 (Or.inr ⟨j, hj, hm, h⟩)))
end sel

end CriticalFK.P211
