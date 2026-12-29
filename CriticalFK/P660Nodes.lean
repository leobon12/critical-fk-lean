import CriticalFK.P660Resample
import CriticalFK.P660Track
import CriticalFK.P651Limit
import CriticalFK.P660Redraw
import CriticalFK.P91Unif

/-! P660: the explicit functions of the past which give disk and target of the next node on a ray, for a countable set of scripts. -/
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P660
open S48 S07

variable {Ω : Type} [MeasurableSpace Ω]

/-- The past: nodes on the ray, root disk, all numbers. -/
abbrev Past (Ω : Type) := (ℕ → Ω) × LoopDisk × Marks

/-- One line of a script: the number of the jump which leads to the node, whether the node is a birth, and the
place `(b, k)` of its target in the lists (entry `k + 1` at `b`). -/
abbrev Line := ℕ × Bool × (List ℕ × ℕ)

def jumpAt (v : CornerPath) (n : ℕ) : ℝ≥0 × Side := (jumpEnumeration v n).getD (0, .left)

/-- Origin and rate of the window, by the script `s` along the ray `a`. -/
def frame (T : TreeSpace Ω) (s : ℕ → Line) (V : ℕ → Ω) : ℕ → ℝ × ℝ
  | 0 => (0, 1)
  | j + 1 => if (s (j + 1)).2.1 then (0, 1) else
      let v := T.path (V j)
      let q := jumpAt v (s (j + 1)).1
      (pinch v q / (frame T s V j).2 + (frame T s V j).1, (frame T s V j).2 / |sideJump v q.2 q.1|)

/-- Disk of the node `j`. -/
def diskOf (T : TreeSpace Ω) (a : List ℕ) (s : ℕ → Line) : ℕ → Past Ω → LoopDisk
  | 0, x => x.2.1
  | j + 1, x => let y := T.disk (T.shift (s (j + 1)).1 (x.1 j))
      if (s (j + 1)).2.1 then turn (x.2.2 (a.take (j + 1)) 0) y else y

/-- Disk and target of the node `j`. -/
def askOf (T : TreeSpace Ω) (a : List ℕ) (s : ℕ → Line) (j : ℕ) (x : Past Ω) : LoopDisk × ℝ :=
  (diskOf T a s j x, (x.2.2 (s j).2.2.1 ((s j).2.2.2 + 1) - (frame T s x.1 j).1) * (frame T s x.1 j).2)

/-- The entries which are read at the node `j`. -/
def Reads (a : List ℕ) (s : ℕ → Line) (j : ℕ) (e : List ℕ × ℕ) : Prop :=
  e = ((s j).2.2.1, (s j).2.2.2 + 1) ∨ ((s j).2.1 = true ∧ e = (a.take j, 0))

theorem frame_congr (T : TreeSpace Ω) (s : ℕ → Line) {V W : ℕ → Ω} : ∀ j, (∀ i < j, V i = W i) → frame T s V j = frame T s W j
  | 0, _ => rfl
  | j + 1, h => by
    have h1 := frame_congr T s j fun i hi => h i (hi.trans (Nat.lt_succ_self j))
    unfold frame
    rw [h1, h j (Nat.lt_succ_self j)]

theorem askOf_congr (T : TreeSpace Ω) (a : List ℕ) (s : ℕ → Line) (j : ℕ) {V W : ℕ → Ω} (h : ∀ i < j, V i = W i) (y : LoopDisk) (m : Marks) :
    askOf T a s j (V, y, m) = askOf T a s j (W, y, m) := by
  unfold askOf
  dsimp only
  rw [frame_congr T s j h]
  congr 1
  cases j with
  | zero => rfl
  | succ j => unfold diskOf; dsimp only; rw [h j (Nat.lt_succ_self j)]

theorem diskOf_put (T : TreeSpace Ω) (a : List ℕ) (s : ℕ → Line) (j : ℕ) {e : List ℕ × ℕ}
    (he : (s j).2.1 = true → e ≠ (a.take j, 0)) (V : ℕ → Ω) (y : LoopDisk) (m : Marks) (t : ℝ) :
    diskOf T a s j (V, y, put m e t) = diskOf T a s j (V, y, m) := by
  cases j with
  | zero => rfl
  | succ j =>
    unfold diskOf
    dsimp only
    split_ifs with hs
    · rw [put_ne m t (he hs).symm]
    · rfl

theorem askOf_put (T : TreeSpace Ω) (a : List ℕ) (s : ℕ → Line) (j : ℕ) {e : List ℕ × ℕ} (he : ¬ Reads a s j e)
    (V : ℕ → Ω) (y : LoopDisk) (m : Marks) (t : ℝ) : askOf T a s j (V, y, put m e t) = askOf T a s j (V, y, m) := by
  have h1 : ((s j).2.2.1, (s j).2.2.2 + 1) ≠ e := fun h => he (Or.inl h.symm)
  unfold askOf
  rw [diskOf_put T a s j (fun hs hc => he (Or.inr ⟨hs, hc⟩))]
  dsimp only
  rw [put_ne m t h1]

/-! Measurability. -/

theorem measurable_label2 : Measurable fun p : LoopDisk × ℝ => p.1.label p.2 := by
  have h : Measurable fun p : LoopDisk × ℝ => (p.1.1.1.2.2, p.1.1.2, p.2) :=
    (measurable_fst.fst.fst.snd.snd).prodMk ((measurable_fst.fst.snd).prodMk measurable_snd)
  exact P91.measurable_label.comp h

theorem measurable_turn2 : Measurable fun p : ℝ × LoopDisk => turn p.1 p.2 := by
  unfold turn
  exact ((measurable_snd.fst.fst).prodMk (measurable_label2.comp measurable_swap)).prodMk measurable_snd.snd

theorem measurable_jumpAt (n : ℕ) : Measurable fun v : CornerPath => jumpAt v n := (P142.measurable_code n).snd

theorem measurable_pinch (n : ℕ) : Measurable fun v : CornerPath => pinch v (jumpAt v n) := by
  have h := measurable_jumpAt n
  have h0 : Measurable fun v : CornerPath => sidePath v .left 0 := P142.measurable_side .left 0
  have e : (fun v : CornerPath => pinch v (jumpAt v n)) = fun v => if (jumpAt v n).2 = .left then
      sidePath v .left 0 - sideLeft v .left (jumpAt v n).1 else sidePath v .left 0 + sidePath v .right (jumpAt v n).1 := by
    funext v; unfold pinch; cases h : (jumpAt v n).2 <;> simp
  rw [e]
  exact Measurable.ite (h.snd (measurableSet_singleton _))
    (h0.sub ((P142.measurable_left_joint .left).comp (measurable_id.prodMk h.fst)))
    (h0.add ((P142.measurable_side_joint .right).comp (measurable_id.prodMk h.fst)))

theorem measurable_height (n : ℕ) : Measurable fun v : CornerPath => sideJump v (jumpAt v n).2 (jumpAt v n).1 := by
  have h := measurable_jumpAt n
  have e : (fun v : CornerPath => sideJump v (jumpAt v n).2 (jumpAt v n).1) = fun v => if (jumpAt v n).2 = .left then
      sidePath v .left (jumpAt v n).1 - sideLeft v .left (jumpAt v n).1 else
      sidePath v .right (jumpAt v n).1 - sideLeft v .right (jumpAt v n).1 := by
    funext v; unfold sideJump; cases h : (jumpAt v n).2 <;> simp
  rw [e]
  have hh (a : Side) : Measurable fun v : CornerPath => sidePath v a (jumpAt v n).1 - sideLeft v a (jumpAt v n).1 :=
    ((P142.measurable_side_joint a).comp (measurable_id.prodMk h.fst)).sub
      ((P142.measurable_left_joint a).comp (measurable_id.prodMk h.fst))
  exact Measurable.ite (h.snd (measurableSet_singleton _)) (hh _) (hh _)

theorem measurable_frame {T : TreeSpace Ω} (hT : IsDiskTree T) (s : ℕ → Line) : ∀ j, Measurable fun V : ℕ → Ω => frame T s V j
  | 0 => measurable_const
  | j + 1 => by
    have ih := measurable_frame hT s j
    have hp : Measurable fun V : ℕ → Ω => T.path (V j) := hT.2.2.1.comp (measurable_pi_apply j)
    unfold frame
    by_cases h : (s (j + 1)).2.1
    · simp only [h, ite_true]; exact measurable_const
    · simp only [h]
      exact ((((measurable_pinch _).comp hp).div ih.snd).add ih.fst).prodMk (ih.snd.div ((measurable_height _).comp hp).abs)

theorem measurable_mark (b : List ℕ) (k : ℕ) : Measurable fun x : Past Ω => x.2.2 b k :=
  (measurable_pi_apply k).comp ((measurable_pi_apply b).comp measurable_snd.snd)

theorem measurable_diskOf {T : TreeSpace Ω} (hT : IsDiskTree T) (a : List ℕ) (s : ℕ → Line) : ∀ j, Measurable (diskOf T a s j)
  | 0 => measurable_snd.fst
  | j + 1 => by
    have hp : Measurable fun x : Past Ω => T.disk (T.shift (s (j + 1)).1 (x.1 j)) :=
      hT.2.1.comp ((hT.2.2.2.1 _).comp ((measurable_pi_apply j).comp measurable_fst))
    unfold diskOf
    by_cases h : (s (j + 1)).2.1
    · simp only [h, ite_true]; exact measurable_turn2.comp ((measurable_mark _ _).prodMk hp)
    · simp only [h]; exact hp

theorem measurable_askOf {T : TreeSpace Ω} (hT : IsDiskTree T) (a : List ℕ) (s : ℕ → Line) (j : ℕ) : Measurable (askOf T a s j) := by
  have hf : Measurable fun x : Past Ω => frame T s x.1 j := (measurable_frame hT s j).comp measurable_fst
  exact (measurable_diskOf hT a s j).prodMk (((measurable_mark _ _).sub hf.fst).mul hf.snd)

end CriticalFK.P660
