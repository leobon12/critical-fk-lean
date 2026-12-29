import CriticalFK.P1590Mode
import CriticalFK.P1727
import CriticalFK.P1943Rim

/-! P1590: the limit mode as a Borel function of the path; it is regular for a typical path. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal Classical
namespace CriticalFK.P1590
open I01 P564 P1193 S07 S48 P660 P908 P1230

/-- Window, source and length of the disk cut off by a jump from the height `y` (lowest before) to the height `z`; `u` is the target. -/
def cut (u : ℝ) (a : Side) (z y J : ℝ) : ℝ × ℝ × ℝ × ℝ :=
  match a with | .left => (u - y, u - z, u - z - J, J) | .right => (u + z, u + y, u + z, J)

/-- The window at a jump `(t, a)` of height `h`; nothing for a positive one. -/
def window (u : ℝ) (v : CornerPath) (j : ℝ≥0 × Side) (h : ℝ) : ℝ × ℝ × ℝ × ℝ :=
  if 0 < h then (0, 0, 0, 1) else cut u j.2 (sidePath v j.2 j.1) (lowM v j.2 j.1) |h|

def signAt (a : Side) (h : ℝ) : Bool × Bool := if 0 < h then (true, decide (a = .right)) else (false, false)

def modeAt (x : ℕ → ℝ) (I : ℕ → Bool) (lo hi u : ℝ) (v : CornerPath) (j : ℝ≥0 × Side) (h : ℝ) : EntryMode × EntryExtra :=
  limMode x I lo hi (signAt j.2 h) (window u v j h).1 (window u v j h).2.1 (window u v j h).2.2.1 (window u v j h).2.2.2

/-- **The limit mode of the detached disk of rank `i`.** -/
def kidMode (x : ℕ → ℝ) (I : ℕ → Bool) (lo hi u : ℝ) (i : ℕ) (v : CornerPath) : EntryMode × EntryExtra :=
  modeAt x I lo hi u v (jumpAt v (rankM v i)) (sideJump v (jumpAt v (rankM v i)).2 (jumpAt v (rankM v i)).1)

/-- The mode from the side and the three numbers `z`, `y`, `h` of the jump. -/
def cutMode (x : ℕ → ℝ) (I : ℕ → Bool) (lo hi u : ℝ) (a : Side) (p : ℝ × ℝ × ℝ) : EntryMode × EntryExtra :=
  if 0 < p.2.2 then limMode x I lo hi (true, decide (a = .right)) 0 0 0 1 else
    limMode x I lo hi (false, false) (cut u a p.1 p.2.1 |p.2.2|).1 (cut u a p.1 p.2.1 |p.2.2|).2.1 (cut u a p.1 p.2.1 |p.2.2|).2.2.1
      (cut u a p.1 p.2.1 |p.2.2|).2.2.2

theorem measurable_cut (u : ℝ) (a : Side) : Measurable fun p : ℝ × ℝ × ℝ => cut u a p.1 p.2.1 |p.2.2| := by
  have h1 : Measurable fun p : ℝ × ℝ × ℝ => |p.2.2| := measurable_abs.comp measurable_snd.snd
  cases a <;> unfold cut <;> dsimp only
  · exact (measurable_const.sub measurable_snd.fst).prodMk ((measurable_const.sub measurable_fst).prodMk
      (((measurable_const.sub measurable_fst).sub h1).prodMk h1))
  · exact (measurable_const.add measurable_fst).prodMk ((measurable_const.add measurable_snd.fst).prodMk
      ((measurable_const.add measurable_fst).prodMk h1))

theorem measurable_cutMode (x : ℕ → ℝ) (I : ℕ → Bool) (lo hi u : ℝ) (a : Side) : Measurable (cutMode x I lo hi u a) :=
  Measurable.ite (measurableSet_lt measurable_const measurable_snd.snd) measurable_const
    ((measurable_limMode x I lo hi (false, false)).comp (measurable_cut u a))

theorem modeAt_eq (x : ℕ → ℝ) (I : ℕ → Bool) (lo hi u : ℝ) (v : CornerPath) (j : ℝ≥0 × Side) (h : ℝ) :
    modeAt x I lo hi u v j h = cutMode x I lo hi u j.2 (sidePath v j.2 j.1, lowM v j.2 j.1, h) := by
  unfold modeAt cutMode window signAt
  split_ifs <;> rfl

theorem measurable_modeAt (x : ℕ → ℝ) (I : ℕ → Bool) (lo hi u : ℝ) {j : CornerPath → ℝ≥0 × Side} (hj : Measurable j) {h : CornerPath → ℝ}
    (hh : Measurable h) : Measurable fun v => modeAt x I lo hi u v (j v) (h v) := by
  have h1 (a : Side) : Measurable fun v : CornerPath => sidePath v a (j v).1 := (P142.measurable_side_joint a).comp (measurable_id.prodMk hj.fst)
  have h2 (a : Side) : Measurable fun v : CornerPath => lowM v a (j v).1 := (measurable_lowM a).comp (measurable_id.prodMk hj.fst)
  have h3 (a : Side) := (measurable_cutMode x I lo hi u a).comp ((h1 a).prodMk ((h2 a).prodMk hh))
  have e : (fun v => modeAt x I lo hi u v (j v) (h v)) = fun v => if (j v).2 = .left then
      cutMode x I lo hi u .left (sidePath v .left (j v).1, lowM v .left (j v).1, h v) else
      cutMode x I lo hi u .right (sidePath v .right (j v).1, lowM v .right (j v).1, h v) := by
    funext v
    rw [modeAt_eq]
    generalize j v = j
    obtain ⟨t, a⟩ := j
    cases a
    · exact (ite_eq_left rfl).symm
    · exact (ite_eq_right (by simp)).symm
  rw [e]
  exact Measurable.ite (hj.snd (measurableSet_singleton Side.left)) (h3 .left) (h3 .right)

theorem measurable_kidMode (x : ℕ → ℝ) (I : ℕ → Bool) (lo hi u : ℝ) (i : ℕ) : Measurable (kidMode x I lo hi u i) :=
  measurable_modeAt x I lo hi u
    (P564.measurable_varying (f := fun (v : CornerPath) n => jumpAt v n) (fun n => measurable_jumpAt n) (measurable_rankM i))
    (P564.measurable_varying (f := fun (v : CornerPath) n => sideJump v (jumpAt v n).2 (jumpAt v n).1) (fun n => measurable_height n)
      (measurable_rankM i))

variable {v : CornerPath} {x : ℕ → ℝ} {I : ℕ → Bool} {lo hi u : ℝ}

theorem kidMode_eq (hr : v ∈ RankSet) {i : ℕ} {t : ℝ≥0} {a : Side} (hj : jumpEnumeration v (bySize v i) = some (t, a)) :
    kidMode x I lo hi u i v = modeAt x I lo hi u v (t, a) (sideJump v a t) := by
  have h : jumpAt v (rankM v i) = (t, a) := by rw [← bySize_eq hr]; unfold jumpAt; rw [hj]; rfl
  unfold kidMode; rw [h]

/-- The numbers of the window of a negative jump. -/
theorem window_ok (hR : CornerRegular v) {t : ℝ≥0} {a : Side} (hj : IsJump v (t, a)) :
    (window u v (t, a) (sideJump v a t)).2.2.1 ≤ (window u v (t, a) (sideJump v a t)).1 ∧
    (window u v (t, a) (sideJump v a t)).2.1 ≤ (window u v (t, a) (sideJump v a t)).2.2.1 + (window u v (t, a) (sideJump v a t)).2.2.2 ∧
    0 < (window u v (t, a) (sideJump v a t)).2.2.2 := by
  unfold window
  split_ifs with h
  · exact ⟨le_rfl, by norm_num, one_pos⟩
  · have h1 := P1943.lowest_left (P183.sidePath_nonneg hR) a hj.1
    rw [lowest_eq (P183.sidePath_nonneg hR) a hj.1] at h1
    have h2 : |sideJump v a t| = sideLeft v a t - sidePath v a t := by rw [abs_of_nonpos (not_lt.1 h), sideJump]; ring
    have h3 : 0 < |sideJump v a t| := abs_pos.2 hj.2.2
    cases a <;> dsimp only [cut] at * <;> refine ⟨?_, ?_, h3⟩ <;> linarith

theorem kidMode_reg (hL : Labels x I lo hi) (hR : CornerRegular v) (hr : v ∈ RankSet) (i : ℕ) :
    0 < jumpSize v (bySize v i) ∧ Reg (kidMode x I lo hi u i v).1 (kidMode x I lo hi u i v).2 := by
  have h1 := P910.bySize_rank hR.2.1 hr i
  refine ⟨P660.jump_pos h1.1, ?_⟩
  obtain ⟨⟨t, a⟩, hj⟩ := Option.isSome_iff_exists.1 h1.1
  have hJ : IsJump v (t, a) := ((P142.isJumpEnumeration.2 v).1 _).2 ⟨_, hj⟩
  rw [kidMode_eq hr hj]
  obtain ⟨g1, g2, g3⟩ := window_ok (u := u) hR hJ
  exact limMode_reg hL g3 g1 g2

end CriticalFK.P1590
