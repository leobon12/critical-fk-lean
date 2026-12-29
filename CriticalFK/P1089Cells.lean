import CriticalFK.P203GenerationCells

/-! P1089: the cells of a finite generation are the active nodes of that depth, under the single
assumption that the layer of every active node stays in the closure of its window. This is weaker
than `P201.GR` (no connectedness, no area), so it applies to a side which contains infinity. The
proofs are those of `P201.off_fill` and `P203.generationCells_succ`. -/
noncomputable section
set_option autoImplicit false
open Set MeasureTheory IGBlueprint
open scoped Classical
namespace CriticalFK.P1089
open S10 P38 P201

/-- The layers of a record stay in the closures of their cells. -/
def Fits (U : Window) (x : Rec) : Prop :=
  ∀ n, idx (off U x.1) n → (x.2 n).trace ⊆ closure (cel (off U x.1) n : Set ℂ)

theorem fill_cell {U : Window} {x : Rec} (hx : Fits U x) {z : ℂ} {i : ℕ}
    (hz : z ∈ cel (off U x.1) i) : z ∈ (fillL U univ x).trace ↔ z ∈ (x.2 i).trace := by
  have hi := (mem_cel.1 hz).2.2
  constructor
  · intro h
    have h1 : closure (x.2 i).trace = (x.2 i).trace := (x.2 i).closed.isClosed.closure_eq
    rw [← h1, mem_closure_iff]
    intro O hO hzO
    obtain ⟨w, ⟨hw1, hw2⟩, hw3⟩ :=
      mem_closure_iff.1 h _ ((cel (off U x.1) i).isOpen.inter hO) ⟨hz, hzO⟩
    rcases hw3 with hw3 | hw3
    · exact absurd hw3 (cel_le _ _ hw1).2
    · simp only [mem_iUnion, exists_prop] at hw3
      obtain ⟨m, ⟨h1, -⟩, h3⟩ := hw3
      obtain ⟨v, h5, h6⟩ := mem_closure_iff.1 (hx m h1 h3) _ (cel (off U x.1) i).isOpen hw1
      have e : m = i := (mem_cel.1 h6).2.1.symm.trans (mem_cel.1 h5).2.1
      subst e
      exact ⟨w, hw2, h3⟩
  · intro h2
    refine subset_closure (Or.inr ?_)
    simp only [mem_iUnion, exists_prop]
    exact ⟨i, ⟨hi, mem_univ _⟩, h2⟩

theorem off_fill {U : Window} {x : Rec} (hx : Fits U x) :
    off U (fillL U univ x) = SW U univ (fun _ => True) x := by
  ext z
  show z ∈ off U (fillL U univ x) ↔ z ∈ SW U univ (fun _ => True) x
  rw [mem_SW, mem_off]
  constructor
  · rintro ⟨h1, h2⟩
    have h3 : z ∈ off U x.1 := ⟨h1, fun h => h2 (fill_sub h)⟩
    exact ⟨h3, fun _ h5 => h2 ((fill_cell hx (mem_cel_ix h3)).2 h5)⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1.1, fun h => h2 ⟨trivial, mem_univ _⟩ ((fill_cell hx (mem_cel_ix h1)).1 h)⟩

theorem cells_succ {U : Window} {c : ℝ} {h : Fld U} {n : ℕ} {A : Fld U → Layer}
    (hG : Fits U (recA U univ (HH (2 * heightGap) (2 * heightGap)) A h))
    (hm : P203.GenerationCells U c h n (A h)) :
    P203.GenerationCells U c h (n + 1)
      (fillA U univ (HH (2 * heightGap) (2 * heightGap)) A h) := by
  let x := recA U univ (HH (2 * heightGap) (2 * heightGap)) A h
  have hoff : off U (fillA U univ (HH (2 * heightGap) (2 * heightGap)) A h) =
      SW U univ (fun _ => True) x := off_fill hG
  constructor
  · intro s hs ha
    cases s with
    | nil => simp at hs
    | cons k s =>
      have hs' : s.length = n + 1 := by simpa using hs
      obtain ⟨i, hi, he⟩ := hm.1 s hs' ha.1
      have hl : nodeLayer U c h s = x.2 i := P203.nodeLayer_eq_generation_filler hi he
      have hk := ha.2
      change CellIndex (nodeState U c h s).1 (nodeLayer U c h s) k at hk
      rw [he, hl] at hk
      change idx (off (cel (off U x.1) i) (x.2 i)) k at hk
      have hz : rationalPoint k ∈ cel (off U x.1) i := off_le _ _ hk.1
      obtain ⟨hz₁, hz₂, _⟩ := mem_cel.1 hz
      have hzS : rationalPoint k ∈ SW U univ (fun _ => True) x :=
        ⟨hz₁, fun _ => by rw [hz₂]; exact hk.1.2⟩
      have hc := fill_cel hzS (mem_univ _)
      have hb := fill_label hzS
      rw [if_pos (mem_univ _), hz₂, ix_rat hk] at hb
      rw [hz₂, ix_rat hk] at hc
      refine ⟨ix (SW U univ (fun _ => True) x) (rationalPoint k), ?_, ?_⟩
      · rw [hoff]; exact (ix_spec hzS).1
      · change (cell (nodeState U c h s).1 (nodeLayer U c h s) k,
          (nodeLayer U c h s).label k) = _
        rw [he, hl, cell_eq, hoff]
        exact Prod.ext hc.symm hb.symm
  · intro k hk
    rw [hoff] at hk
    have hzS : rationalPoint k ∈ SW U univ (fun _ => True) x := hk.1
    let i := ix (off U x.1) (rationalPoint k)
    have hi : idx (off U (A h)) i := (ix_spec hzS.1).1
    have hzO : rationalPoint k ∈ off (cel (off U x.1) i) (x.2 i) :=
      ⟨mem_cel_ix hzS.1, hzS.2 ⟨trivial, mem_univ _⟩⟩
    let j := ix (off (cel (off U x.1) i) (x.2 i)) (rationalPoint k)
    have hj : idx (off (cel (off U x.1) i) (x.2 i)) j := (ix_spec hzO).1
    obtain ⟨s, hs, ha, he⟩ := hm.2 i hi
    have hl : nodeLayer U c h s = x.2 i := P203.nodeLayer_eq_generation_filler hi he
    have hc := fill_cel hzS (mem_univ _)
    have hb := fill_label hzS
    rw [ix_rat hk, if_pos (mem_univ _)] at hb
    rw [ix_rat hk] at hc
    refine ⟨j :: s, by simp [hs], ⟨ha, ?_⟩, ?_⟩
    · change CellIndex (nodeState U c h s).1 (nodeLayer U c h s) j
      rw [he, hl]
      exact hj
    · change (cell (nodeState U c h s).1 (nodeLayer U c h s) j,
        (nodeLayer U c h s).label j) = _
      rw [he, hl, cell_eq, hoff]
      exact Prod.ext hc.symm hb.symm

/-- **All generations at once**, from the layers of the active nodes. -/
theorem generationCells {U : Window} {c : ℝ} {h : Fld U}
    (hl : ∀ a, ActiveNode U c h a →
      (nodeLayer U c h a).trace ⊆ closure (points (nodeState U c h a).1)) (n : ℕ) :
    P203.GenerationCells U c h n (P203.generationLayer U c n h) := by
  induction n with
  | zero => exact P203.generationCells_zero U c h
  | succ n ih =>
    refine cells_succ (fun i hi => ?_) ih
    obtain ⟨s, -, ha, he⟩ := ih.2 i hi
    have h1 := hl s ha
    rw [P203.nodeLayer_eq_generation_filler hi he, he] at h1
    exact h1

end CriticalFK.P1089
