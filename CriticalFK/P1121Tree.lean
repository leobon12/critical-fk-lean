import CriticalFK.P1121Layer

/-! The whole tree of the pulled field, vertex by vertex: every vertex of the exterior tree is
the pull of a vertex of the disk tree, and the children correspond one to one. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory IGBlueprint Bornology
open SupercriticalConformalCovariance SupercriticalConformalCovariance.ZBConformal
open scoped Classical
namespace CriticalFK.P1121
open S10

variable {p q : ℂ}

theorem restrict_fl {D W : Window} (hWD : W ≤ D) (k : Fld D) :
    restrictField (pull p q W) (fl p q D k) = fl p q W (restrictField W k) := by
  have h1 : P201.pn W q ≤ P201.pn D q := fun _ h => ⟨hWD h.1, h.2⟩
  have h2 : pull p q W ≤ pull p q D := P38.conformalPullWindow_mono (g_conf p q) h1
  unfold fl
  rw [P202.restrict_restrict hWD (P201.pn_le W q),
    P38.restrict_distPullback (pull_bij p q D) (pull_bij p q W) h2 h1,
    P202.restrict_restrict (P201.pn_le D q) h1]

/-- The new name of a child. -/
def J (p q : ℂ) (D : Window) (c : ℝ) (k : Fld D) (t : List ℕ) (i : ℕ) : ℕ :=
  P201.ix (P201.off (P201.pn (P38.nodeState D c k t).1 q) (P38.nodeLayer D c k t))
    (g p q (rationalPoint i))

/-- The new name of a vertex. -/
abbrev tau (p q : ℂ) (D : Window) (c : ℝ) (k : Fld D) : List ℕ → List ℕ :=
  P38.treeReindex (J p q D c k)

theorem child_bij (hr : ∀ n, rationalPoint n ≠ q) (W : Window) (A : Layer) :
    BijOn (fun i => P201.ix (P201.off (P201.pn W q) A) (g p q (rationalPoint i)))
      {i | CellIndex (pull p q W) (tgt p q W A) i} {i | CellIndex W A i} := by
  have h := P38.conformalIndex_bijOn (pull_bij p q W) A
  rwa [show {n | CellIndex (P201.pn W q) A n} = {n | CellIndex W A n} from
    Set.ext fun n => cellIndex_pn hr] at h

theorem child_cell (hr : ∀ n, rationalPoint n ≠ q) (W : Window) (A : Layer) {i : ℕ}
    (hi : CellIndex (pull p q W) (tgt p q W A) i) :
    cell (pull p q W) (tgt p q W A) i =
      pull p q (cell W A (P201.ix (P201.off (P201.pn W q) A) (g p q (rationalPoint i)))) := by
  have h := P38.conformalPullLayer_image_cell (pull_bij p q W) A hi
  rw [cell_pn hr] at h
  exact P38.conformalPullWindow_eq_of_image (g_conf p q)
    ((P202.cell_le' _ _ _).trans (P38.conformalPullWindow_le (g_conf p q) _)) h

section
variable (hr : ∀ n, rationalPoint n ≠ q) {D : Window} {c : ℝ} {k : Fld D}
  (hk : ∀ s, P38.ActiveNode D c k s → Same (pull p q (P38.nodeState D c k s).1)
    (src p q (P38.nodeState D c k s).1 (P38.nodeState D c k s).2
      (restrictField (P38.nodeState D c k s).1 k))
    (tgt p q (P38.nodeState D c k s).1 (P38.nodeLayer D c k s)))
include hk

theorem node_same {s t : List ℕ} (ht : P38.ActiveNode D c k t)
    (he : P38.nodeState (pull p q D) c (fl p q D k) s =
      (pull p q (P38.nodeState D c k t).1, (P38.nodeState D c k t).2)) :
    Same (pull p q (P38.nodeState D c k t).1) (P38.nodeLayer (pull p q D) c (fl p q D k) s)
      (tgt p q (P38.nodeState D c k t).1 (P38.nodeLayer D c k t)) := by
  have hL : P38.nodeLayer (pull p q D) c (fl p q D k) s = src p q (P38.nodeState D c k t).1
      (P38.nodeState D c k t).2 (restrictField (P38.nodeState D c k t).1 k) := by
    unfold P38.nodeLayer
    rw [he]
    dsimp only
    rw [restrict_fl (P38.node_domain_subset_root D c k t)]
    rfl
  rw [hL]; exact hk t ht

include hr

theorem tree_states (s : List ℕ) (hs : P38.ActiveNode (pull p q D) c (fl p q D k) s) :
    P38.ActiveNode D c k (tau p q D c k s) ∧ P38.nodeState (pull p q D) c (fl p q D k) s =
      (pull p q (P38.nodeState D c k (tau p q D c k s)).1, (P38.nodeState D c k (tau p q D c k s)).2) := by
  induction s with
  | nil => exact ⟨trivial, rfl⟩
  | cons i s ih =>
    obtain ⟨ht, he⟩ := ih hs.1
    have hL := node_same hk ht he
    have hi := hs.2
    rw [he] at hi
    have hi' := (P38.cellIndex_of_trace_eq _ hL.1 i).1 hi
    refine ⟨⟨ht, (child_bij hr _ _).mapsTo hi'⟩, ?_⟩
    change (cell _ (P38.nodeLayer (pull p q D) c (fl p q D k) s) i,
      (P38.nodeLayer (pull p q D) c (fl p q D k) s).label i) = _
    rw [he]
    exact Prod.ext ((P38.cell_of_trace_eq _ hL.1 i).trans (child_cell hr _ _ hi')) (hL.2 i hi')

theorem tree_children (s : List ℕ) (hs : P38.ActiveNode (pull p q D) c (fl p q D k) s) :
    BijOn (J p q D c k (tau p q D c k s))
      {i | CellIndex (P38.nodeState (pull p q D) c (fl p q D k) s).1
        (P38.nodeLayer (pull p q D) c (fl p q D k) s) i}
      {i | CellIndex (P38.nodeState D c k (tau p q D c k s)).1
        (P38.nodeLayer D c k (tau p q D c k s)) i} := by
  obtain ⟨ht, he⟩ := tree_states hr hk s hs
  have hL := node_same hk ht he
  have e : {i | CellIndex (P38.nodeState (pull p q D) c (fl p q D k) s).1
        (P38.nodeLayer (pull p q D) c (fl p q D k) s) i} =
      {i | CellIndex (pull p q (P38.nodeState D c k (tau p q D c k s)).1)
        (tgt p q (P38.nodeState D c k (tau p q D c k s)).1 (P38.nodeLayer D c k (tau p q D c k s))) i} := by
    ext i
    rw [he]
    exact P38.cellIndex_of_trace_eq _ hL.1 i
  rw [e]
  exact child_bij hr _ _

theorem tau_inj : InjOn (tau p q D c k) {s | P38.ActiveNode (pull p q D) c (fl p q D k) s} :=
  P38.treeReindex_injective (fun _ _ => Iff.rfl) fun s hs => (tree_children hr hk s hs).injOn

end
end CriticalFK.P1121
