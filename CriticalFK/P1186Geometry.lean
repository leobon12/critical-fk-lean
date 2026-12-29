import CriticalFK.P1186Layer

/-! P1186, part 5: the cells of one generation inside one node are its children. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory IGBlueprint
open scoped Classical
namespace CriticalFK.P1186
open S10 P201

/-- Two nodes of the same depth with a common point are equal. -/
theorem node_unique {U : Window} {c : ℝ} {h : Fld U} {z : ℂ} :
    ∀ s s' : List ℕ, s.length = s'.length → z ∈ points (P38.nodeState U c h s).1 →
      z ∈ points (P38.nodeState U c h s').1 → s = s'
  | [], s', hl, _, _ => (List.length_eq_zero_iff.1 hl.symm).symm
  | i :: s, [], hl, _, _ => by simp at hl
  | i :: s, j :: s', hl, h1, h2 => by
    have e := node_unique s s' (by simpa using hl) (P202.cell_le' _ _ _ h1)
      (P202.cell_le' _ _ _ h2)
    subst e
    exact congrArg (· :: s) (P202.cell_unique h1 h2)

theorem child_of_generation {U : Window} {c : ℝ} {h : Fld U} {A : Layer} {s : List ℕ}
    (hg : P203.GenerationCells U c h s.length A) {z : ℂ}
    (hz : z ∈ points (P38.nodeState U c h s).1) (hzA : z ∈ off U A) :
    ∃ i, P38.ActiveNode U c h (i :: s) ∧
      P38.nodeState U c h (i :: s) = (cel (off U A) (ix (off U A) z), A.label (ix (off U A) z)) := by
  obtain ⟨s', hl, ha, he⟩ := hg.2 _ (ix_spec hzA).1
  cases s' with
  | nil => simp at hl
  | cons i s' =>
    have hz' : z ∈ points (P38.nodeState U c h (i :: s')).1 := by
      rw [he]; exact mem_cel_ix hzA
    have e : s' = s := node_unique s' s (by simpa using hl) (P202.cell_le' _ _ _ hz') hz
    subst e
    exact ⟨i, ha, he⟩

/-- A connected set off the layer lies in the cell of each of its points. -/
theorem subset_cel {U : Window} {A : Layer} {S : Set ℂ} (hS : IsPreconnected S)
    (hSA : S ⊆ points U \ A.trace) {z : ℂ} (hz : z ∈ S) :
    S ⊆ points (cel (off U A) (ix (off U A) z)) := by
  have hzo : z ∈ off U A := hSA hz
  obtain ⟨h1, h2⟩ := ix_spec hzo
  rw [cel_idx h1]
  have h3 : z ∈ connectedComponentIn (off U A : Set ℂ) (rationalPoint (ix (off U A) z)) := h2
  have h4 := hS.subset_connectedComponentIn hz hSA
  change S ⊆ connectedComponentIn (off U A : Set ℂ) (rationalPoint (ix (off U A) z))
  rw [connectedComponentIn_eq h3]
  exact h4

/-- A small rational ball in an open set. -/
theorem exists_rational_ball {W : Window} (hW : (points W).Nonempty) :
    ∃ q m : ℕ, closedBall (rationalPoint q) (1 / ((m : ℝ) + 1)) ⊆ points W := by
  obtain ⟨x, hx⟩ := hW
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 W.isOpen x hx
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt (half_pos hε)
  obtain ⟨q, hq⟩ := P202.denseRange_rationalPoint.exists_mem_open (isOpen_ball (x := x))
    (nonempty_ball.2 (by positivity : (0 : ℝ) < 1 / ((m : ℝ) + 1)))
  refine ⟨q, m, fun w hw => hb ?_⟩
  rw [mem_closedBall] at hw
  rw [mem_ball] at hq ⊢
  linarith [dist_triangle w (rationalPoint q) x]

end CriticalFK.P1186
