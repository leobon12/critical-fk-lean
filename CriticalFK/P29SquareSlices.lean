import CriticalFK.P29SquareEnergy
import Mathlib.MeasureTheory.Group.Integral

noncomputable section
open Set MeasureTheory Filter Topology Metric
open scoped ENNReal NNReal

namespace CriticalFK.P29

theorem squareSliceEnergy_nonneg {F : ℂ → ℝ} (hF : ∀ z, 0 ≤ F z) (c : ℂ) (t : ℝ) :
    0 ≤ squareSliceEnergy F c t := by
  unfold squareSliceEnergy
  exact add_nonneg (add_nonneg (add_nonneg
    (integral_nonneg fun _ => hF _) (integral_nonneg fun _ => hF _))
    (integral_nonneg fun _ => hF _)) (integral_nonneg fun _ => hF _)

theorem integrable_squareSliceEnergy {F : ℂ → ℝ} (hF : Integrable F) (c : ℂ) :
    Integrable (squareSliceEnergy F c) := by
  have h0 := integrable_integral_complex_coordinate 0 hF
  have h1 := integrable_integral_complex_coordinate 1 hF
  exact (((h1.comp_sub_left c.re).add (h1.comp_add_left c.re)).add
    (h0.comp_sub_left c.im)).add (h0.comp_add_left c.im)

theorem integral_squareSliceEnergy {F : ℂ → ℝ} (hF : Integrable F) (c : ℂ) :
    (∫ t : ℝ, squareSliceEnergy F c t) = 4 * ∫ z, F z := by
  have h0 := integrable_integral_complex_coordinate 0 hF
  have h1 := integrable_integral_complex_coordinate 1 hF
  have e3 := integral_add (((h1.comp_sub_left c.re).add (h1.comp_add_left c.re)).add
      (h0.comp_sub_left c.im)) (h0.comp_add_left c.im)
  have e2 := integral_add ((h1.comp_sub_left c.re).add (h1.comp_add_left c.re))
      (h0.comp_sub_left c.im)
  have e1 := integral_add (h1.comp_sub_left c.re) (h1.comp_add_left c.re)
  simp only [Pi.add_apply] at e1 e2 e3
  unfold squareSliceEnergy
  rw [e3, e2, e1,
    integral_sub_left_eq_self (fun y => ∫ x : ℝ, F (coordinateLine 1 y x)) volume c.re,
    integral_add_left_eq_self (fun y => ∫ x : ℝ, F (coordinateLine 1 y x)) c.re,
    integral_sub_left_eq_self (fun y => ∫ x : ℝ, F (coordinateLine 0 y x)) volume c.im,
    integral_add_left_eq_self (fun y => ∫ x : ℝ, F (coordinateLine 0 y x)) c.im,
    ← integral_complex_coordinate 1 F hF, ← integral_complex_coordinate 0 F hF]
  ring

/-- Almost every centered square has four good sides simultaneously. -/
theorem radial_ae_square_energy (f : OpenPartialHomeomorph ℂ ℂ) {A : ℝ}
    (hA : 1 ≤ A) (H : ℝ≥0) (h : RadialControl f f.source A H)
    {c : ℂ} {b : ℝ} (hb : 0 < b) (hs : closedBall c (6 * b) ⊆ f.source)
    {F : ℂ → ℝ} (hF : Integrable F) (hF0 : ∀ z, 0 ≤ F z)
    (hFd : ∀ z ∈ closedBall c (4 * b), ‖fderiv ℝ f z‖ ^ 2 ≤ F z) :
    ∀ᵐ t : ℝ, 0 ≤ t → t ≤ b →
      ∀ p ∈ rectangle (c.re - t) (c.re + t) (c.im - t) (c.im + t),
      dist (f p) (f c) ^ 2 ≤ 32 * t * squareSliceEnergy F c t := by
  have h0 := radial_ae_line_energy_increments f hA H h hb hs hF hF0 hFd 0
  have h1 := radial_ae_line_energy_increments f hA H h hb hs hF hF0 hFd 1
  filter_upwards [(Measure.measurePreserving_sub_left volume c.re).quasiMeasurePreserving.ae h1,
    (measurePreserving_add_left volume c.re).quasiMeasurePreserving.ae h1,
    (Measure.measurePreserving_sub_left volume c.im).quasiMeasurePreserving.ae h0,
    (measurePreserving_add_left volume c.im).quasiMeasurePreserving.ae h0]
    with t hl hr hd hu
  intro ht htb p hp
  have hsub (i : Fin 2) : Icc (coordinate i c - t) (coordinate i c + t) ⊆
      Icc (coordinate i c - 2 * b) (coordinate i c + 2 * b) :=
    Icc_subset_Icc (by linarith) (by linarith)
  have hrect : rectangle (c.re - t) (c.re + t) (c.im - t) (c.im + t) ⊆ f.source := by
    intro z hz
    have hh := coordinateLine_mem_closedBall 0 (hsub 1 hz.2) (hsub 0 hz.1)
    have hzball : z ∈ closedBall c (4 * b) := by
      convert hh using 1
      apply Complex.ext <;> rfl
    exact hs ((closedBall_subset_closedBall (by linarith)) hzball)
  apply square_displacement_sq_le f ht hrect hF0 _ hp
  intro i y hy u hu' v hv
  fin_cases i
  · rcases hy with rfl | hy
    · exact hd (by constructor <;> dsimp [transverse] <;> linarith)
        u (hsub 0 hu') v (hsub 0 hv)
    · rcases hy with rfl
      exact hu (by constructor <;> dsimp [transverse] <;> linarith)
        u (hsub 0 hu') v (hsub 0 hv)
  · rcases hy with rfl | hy
    · exact hl (by constructor <;> dsimp [transverse] <;> linarith)
        u (hsub 1 hu') v (hsub 1 hv)
    · rcases hy with rfl
      exact hr (by constructor <;> dsimp [transverse] <;> linarith)
        u (hsub 1 hu') v (hsub 1 hv)

end CriticalFK.P29
