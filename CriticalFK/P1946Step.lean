import CriticalFK.P1946Follow
import CriticalFK.P1946Window
import CriticalFK.P1854Births
import CriticalFK.P660Track

/-! P1946: the length path of one step and the window of the child. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open IGBlueprint hiding Side
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1946
open S07 P1854
open S48 (Rim lowest bySize)

/-- What `P1854.StepFacts` says of the path of a step. -/
structure PathOK (v : CornerPath) : Prop where
  nonneg : ∀ a t, 0 ≤ sidePath v a t
  one : sidePath v .left 0 + sidePath v .right 0 = 1

theorem nonneg_of {v : CornerPath} (h : CornerRegular v) (a : Side) (t : ℝ≥0) : 0 ≤ sidePath v a t := by
  rcases lt_or_ge (t : ℝ≥0∞) v.1 with ht | ht
  · have := h.2.2.2.1 t ht
    cases a
    · exact this.1.le
    · exact this.2.le
  · unfold sidePath
    rw [h.2.2.2.2.2.1 t ht]
    cases a <;> exact le_rfl

theorem path_ok {w : P650.Smp} (h : StepFacts w) : PathOK (P650.path w) :=
  ⟨nonneg_of h.regular, h.step.2.2.2.2.2.2.2.1⟩

variable {v : CornerPath}

/-- The lowest height is the greatest lower bound before the time. -/
theorem lowest_glb (h : PathOK v) (a : Side) {t : ℝ≥0} (ht : 0 < t) : IsGLB (sidePath v a '' Iio t) (lowest v a t) := by
  refine isGLB_csInf ⟨_, 0, ht, rfl⟩ ⟨0, ?_⟩
  rintro _ ⟨s, -, rfl⟩; exact h.nonneg a s

theorem lowest_nonneg (h : PathOK v) (a : Side) {t : ℝ≥0} (ht : 0 < t) : 0 ≤ lowest v a t :=
  (lowest_glb h a ht).2 (by rintro _ ⟨s, -, rfl⟩; exact h.nonneg a s)

theorem lowest_left (h : PathOK v) (a : Side) {t : ℝ≥0} (ht : 0 < t) : lowest v a t ≤ sideLeft v a t := by
  have := lt_bot ht
  refine ge_of_tendsto (left_tendsto v a t) ?_
  filter_upwards [self_mem_nhdsWithin] with s hs using (lowest_glb h a ht).1 (mem_image_of_mem _ hs)

theorem lowest_zero (h : PathOK v) (a : Side) {t : ℝ≥0} (ht : 0 < t) : lowest v a t ≤ sidePath v a 0 :=
  (lowest_glb h a ht).1 (mem_image_of_mem _ ht)

theorem good_path (h : PathOK v) : P660.PathGood v :=
  ⟨h.nonneg, fun n j hj a => lowest_left h a ((P142.isJumpEnumeration.2 v).1 j |>.2 ⟨n, hj⟩).1⟩

/-! ### Windows, scaled by the length of the whole rim: L x = len (own x) + L origin -/

/-- `Rim.pass` in numbers, if a window is left. -/
structure Passed (R R' : Rim) (v : CornerPath) (j : ℝ≥0 × Side) : Prop where
  birth : R'.birth = R.birth
  rate : R'.rate = R.rate / |sideJump v j.2 j.1|
  lt : R'.lo < R'.hi
  lo : R'.lo = max R.lo (R.back (match j.2 with | .left => sidePath v .left 0 - lowest v .left j.1 | .right => sidePath v .left 0 + sidePath v .right j.1))
  hi : R'.hi = min R.hi (R.back (match j.2 with | .left => sidePath v .left 0 - sidePath v .left j.1 | .right => sidePath v .left 0 + lowest v .right j.1))
  origin : R'.origin = R.back (match j.2 with | .left => sidePath v .left 0 - sideLeft v .left j.1 | .right => sidePath v .left 0 + sidePath v .right j.1)

/-- The numbers of the window of a cut off piece, before one looks whether it is empty. -/
def wLo (R : Rim) (v : CornerPath) (j : ℝ≥0 × Side) : ℝ :=
  max R.lo (R.back (match j.2 with | .left => sidePath v .left 0 - lowest v .left j.1 | .right => sidePath v .left 0 + sidePath v .right j.1))
def wHi (R : Rim) (v : CornerPath) (j : ℝ≥0 × Side) : ℝ :=
  min R.hi (R.back (match j.2 with | .left => sidePath v .left 0 - sidePath v .left j.1 | .right => sidePath v .left 0 + lowest v .right j.1))

theorem pass_cases (R : Rim) (v : CornerPath) (j : ℝ≥0 × Side) (b : List ℕ) :
    (wLo R v j < wHi R v j ∧ Passed R (R.pass v j.1 j.2 b) v j) ∨ (¬ wLo R v j < wHi R v j ∧ R.pass v j.1 j.2 b = Rim.whole b) := by
  obtain ⟨t, a⟩ := j
  cases a
  · by_cases h : wLo R v (t,.left) < wHi R v (t,.left)
    · refine .inl ⟨h, ?_⟩
      have e : R.pass v t .left b = ⟨R.birth, wLo R v (t,.left), wHi R v (t,.left), R.back _, R.rate / |sideJump v .left t|⟩ := ite_eq_left h
      rw [e]
      exact ⟨rfl, rfl, h, rfl, rfl, rfl⟩
    · exact .inr ⟨h, ite_eq_right h⟩
  · by_cases h : wLo R v (t,.right) < wHi R v (t,.right)
    · refine .inl ⟨h, ?_⟩
      have e : R.pass v t .right b = ⟨R.birth, wLo R v (t,.right), wHi R v (t,.right), R.back _, R.rate / |sideJump v .right t|⟩ := ite_eq_left h
      rw [e]
      exact ⟨rfl, rfl, h, rfl, rfl, rfl⟩
    · exact .inr ⟨h, ite_eq_right h⟩

end CriticalFK.P1946
