import CriticalFK.P1860Cut
import CriticalFK.P472Curve
import CriticalFK.P472Ends
import CriticalFK.P183Finite

/-! P1905, part 1: heights of boundary points, and the points of the initial front. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology Metric
open scoped ENNReal NNReal
namespace CriticalFK.P1905
open K13 S04 S07 P472

/-- Length of the rim between the point z and the target y, on one side. -/
def hgt (ν : Measure ℂ) (y : ℂ) (a : Side) (z : ℂ) : ℝ :=
  match a with
  | .left => arc ν z y
  | .right => arc ν y z

/-- The point at distance q from the target, on one side. -/
def lab (ν : Measure ℂ) (M : ℝ) (y : ℂ) (a : Side) (q : ℝ) : ℂ := boundaryLabel ν y ((if S07.toBool a then q else -q) / M)

variable {ν : Measure ℂ} {M : ℝ} {y : ℂ}

theorem hgt_lab (hM : 0 < M) (H : CircleLength ν M) (hy : ‖y‖ = 1) (a : Side) {q : ℝ} (hq : q ∈ Ioo 0 M) : hgt ν y a (lab ν M y a q) = q := by
  have h1 : 0 < q / M := div_pos hq.1 hM
  have h2 : q / M < 1 := (div_lt_one hM).2 hq.2
  have e : M * (q / M) = q := mul_div_cancel₀ _ hM.ne'
  cases a
  · have hz : ‖lab ν M y .left q‖ = 1 := P91.label_mem ν hy _
    show arc ν _ y = q
    rw [P1860.arc_turn hM H, P468.coord_change hM H (a := y) hy hz hy, P1860.turn_self hM H hy]
    have h3 : lengthTurn ν y (lab ν M y .left q) = 1 - q / M := by
      unfold lab
      rw [P468.coord_label hM H hy]
      rw [show (if S07.toBool .left then q else -q) = -q from rfl]
      rw [Int.fract_eq_iff]
      exact ⟨by linarith, by linarith, -1, by push_cast; ring⟩
    rw [h3, show Int.fract (0 - (1 - q / M)) = q / M from Int.fract_eq_iff.2 ⟨h1.le, h2, -1, by push_cast; ring⟩, e]
  · show arc ν y _ = q
    rw [P1860.arc_turn hM H]
    unfold lab
    rw [P468.coord_label hM H hy]
    rw [show (if S07.toBool .right then q else -q) = q from rfl]
    rw [Int.fract_eq_self.2 ⟨h1.le, h2⟩, e]

theorem lab_hgt (hM : 0 < M) (H : CircleLength ν M) (hy : ‖y‖ = 1) (a : Side) {z : ℂ} (hz : ‖z‖ = 1) (hne : z ≠ y) :
    hgt ν y a z ∈ Ioo 0 M ∧ lab ν M y a (hgt ν y a z) = z := by
  obtain ⟨q, hq, e⟩ := run_all hM H hy (S07.toBool a) hz
  have h0 : boundaryLabel ν y 0 = y := label_int ν y (by simp)
  have k0 : q ≠ 0 := by
    rintro rfl
    refine hne ?_
    rw [← e, show (if S07.toBool a then (0 : ℝ) else -0) / M = 0 by simp]; exact h0
  have k1 : q ≠ M := by
    rintro rfl
    refine hne ?_
    rw [← e]
    exact label_int ν y (by
      cases a
      · rw [show (if S07.toBool .left then q else -q) = -q from rfl, neg_div, div_self hM.ne', Int.fract_eq_iff]
        exact ⟨le_rfl, one_pos, -1, by push_cast; ring⟩
      · rw [show (if S07.toBool .right then q else -q) = q from rfl, div_self hM.ne', Int.fract_one])
  have hq' : q ∈ Ioo 0 M := ⟨lt_of_le_of_ne hq.1 (Ne.symm k0), lt_of_le_of_ne hq.2 k1⟩
  have e' : lab ν M y a q = z := e
  have h1 := hgt_lab hM H hy a hq'
  rw [e'] at h1
  rw [h1]; exact ⟨hq', e'⟩

theorem lab_cont (hM : 0 < M) (H : CircleLength ν M) (hy : ‖y‖ = 1) (a : Side) : Continuous (lab ν M y a) := run_cont hM H hy (S07.toBool a)

theorem lab_unit (hy : ‖y‖ = 1) (a : Side) (q : ℝ) : ‖lab ν M y a q‖ = 1 := P91.label_mem ν hy _

/-- A point has points of both sides near it. -/
theorem neighbours (hM : 0 < M) (H : CircleLength ν M) (hy : ‖y‖ = 1) (a : Side) {z : ℂ} (hz : ‖z‖ = 1) (hne : z ≠ y) {r : ℝ} (hr : 0 < r) :
    ∃ z₁ ∈ ball z r, ∃ z₂ ∈ ball z r, ‖z₁‖ = 1 ∧ ‖z₂‖ = 1 ∧ hgt ν y a z₁ < hgt ν y a z ∧ hgt ν y a z < hgt ν y a z₂ := by
  obtain ⟨h1, h2⟩ := lab_hgt hM H hy a hz hne
  set q := hgt ν y a z with hq
  obtain ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.1 (((isOpen_ball : IsOpen (ball z r)).preimage (lab_cont hM H hy a)).inter (isOpen_Ioo (a := 0) (b := M))) q
    ⟨by show _ ∈ ball z r; rw [h2]; exact mem_ball_self hr, h1⟩
  have b1 := hb (show q - δ / 2 ∈ ball q δ by rw [mem_ball, Real.dist_eq, show q - δ / 2 - q = -(δ / 2) by ring, abs_neg, abs_of_pos (by linarith)]; linarith)
  have b2 := hb (show q + δ / 2 ∈ ball q δ by rw [mem_ball, Real.dist_eq, show q + δ / 2 - q = δ / 2 by ring, abs_of_pos (by linarith)]; linarith)
  exact ⟨_, b1.1, _, b2.1, lab_unit hy a _, lab_unit hy a _, by rw [hgt_lab hM H hy a b1.2]; linarith, by rw [hgt_lab hM H hy a b2.2]; linarith⟩

end CriticalFK.P1905
