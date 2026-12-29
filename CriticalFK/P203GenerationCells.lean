import CriticalFK.P203Generations
import CriticalFK.P201Sweep

/-! The cells of a revealed finite generation are exactly the active nodes
at that depth of P38's original field reader, with their physical heights. -/
noncomputable section
set_option autoImplicit false
open Set MeasureTheory IGBlueprint
open scoped Classical

namespace CriticalFK.P203
open S10 P38 P201

def GenerationCells (U : Window) (c : ℝ) (h : Fld U) (n : ℕ) (A : Layer) : Prop :=
  (∀ s : List ℕ, s.length = n + 1 → ActiveNode U c h s →
    ∃ i, idx (off U A) i ∧ nodeState U c h s = (cel (off U A) i, A.label i)) ∧
  ∀ i, idx (off U A) i → ∃ s : List ℕ,
    s.length = n + 1 ∧ ActiveNode U c h s ∧
      nodeState U c h s = (cel (off U A) i, A.label i)

theorem generationCells_zero (U : Window) (c : ℝ) (h : Fld U) :
    GenerationCells U c h 0 (rootLayer U c h) := by
  constructor
  · intro s hs ha
    obtain ⟨i, rfl⟩ := List.length_eq_one_iff.1 hs
    exact ⟨i, (activeNode_singleton U c h i).1 ha,
      (nodeState_singleton U c h i).trans (by rw [cell_eq])⟩
  · intro i hi
    exact ⟨[i], rfl, (activeNode_singleton U c h i).2 hi,
      (nodeState_singleton U c h i).trans (by rw [cell_eq])⟩

theorem nodeLayer_eq_generation_filler {U : Window} {c : ℝ} {h : Fld U}
    {s : List ℕ} {A : Layer} {i : ℕ}
    (hi : idx (off U A) i)
    (he : nodeState U c h s = (cel (off U A) i, A.label i)) :
    nodeLayer U c h s = FF U univ (HH (2 * heightGap) (2 * heightGap)) i A h := by
  rw [nodeLayer, he, FF, if_pos ⟨hi, mem_univ _⟩]
  rfl

theorem generationCells_succ {U : Window} {c : ℝ} {h : Fld U} {n : ℕ}
    {A : Fld U → Layer}
    (hG : GR U univ (recA U univ (HH (2 * heightGap) (2 * heightGap)) A h))
    (hm : GenerationCells U c h n (A h)) :
    GenerationCells U c h (n + 1)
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
      have hl : nodeLayer U c h s = x.2 i := nodeLayer_eq_generation_filler hi he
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
    have hl : nodeLayer U c h s = x.2 i := nodeLayer_eq_generation_filler hi he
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

theorem ae_generationCells (hF : S43.U6_1a)
    {U : Window} (hU : S43.BoundedDisk U) (c : ℝ) :
    ∀ᵐ h ∂gffLaw U (fun _ => c), ∀ n : ℕ,
      GenerationCells U c h n (generationLayer U c n h) := by
  filter_upwards [ae_generation_filling_regular hF hU c] with h hh n
  induction n with
  | zero => exact generationCells_zero U c h
  | succ n ih => exact generationCells_succ (hh n) ih

end CriticalFK.P203
