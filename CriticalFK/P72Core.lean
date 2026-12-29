import CriticalFK.P72CoreSeries
import CriticalFK.S03StatementsAnalytic
import CriticalFK.S03StatementsCombinatorics

/-! U3.core from the coefficient identity E3.2. -/
noncomputable section
open Filter Set
open scoped Topology ENNReal
namespace CriticalFK.P72
open S03

theorem X_sq : X^2 = 1/32 := by
  unfold X; rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
theorem X_pos : 0 < X := by unfold X; positivity
theorem X_pow (n : ℕ) : X^(2*n) = (1/32 : ℝ)^n := by rw [pow_mul, X_sq]

theorem diskPartition_series (p : ℕ) (x : ℝ) :
    diskPartition p x = ∑' N : ℕ, diskCoefficient p N * ENNReal.ofReal x ^ N := by
  unfold diskPartition diskCoefficient
  simp_rw [← ENNReal.tsum_mul_right]
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun D => ?_
  rw [tsum_eq_single (diskVolume D)]
  · simp [diskWeight]
  · intro N hN; simp [Ne.symm hN]

theorem Z_summable_of (h : S03.E3_2) : Summable (fun n => S03.Z n * (1/32 : ℝ)^n) := by
  have hf := h.2.2.2.2 X X_pos.le le_rfl
  have hge : 1 ≤ F 2 X := by
    rw [hf]
    have : 0 ≤ ∑' n : ℕ, S03.Z n * X^(2*n) :=
      tsum_nonneg fun n => mul_nonneg (Z_nonneg n) (pow_nonneg X_pos.le _)
    linarith
  have hfin : diskPartition 2 X ≠ ⊤ := by
    intro ht; rw [F, ht] at hge; norm_num at hge
  have h1 : (∑' n : ℕ, diskCoefficient 2 (2*n) * ENNReal.ofReal X ^ (2*n)) ≠ ⊤ := by
    refine ne_top_of_le_ne_top hfin ?_
    rw [diskPartition_series]
    exact ENNReal.tsum_comp_le_tsum_of_injective (f := fun n : ℕ => 2*n)
      (fun a b h => by simpa using h)
      (fun N => diskCoefficient 2 N * ENNReal.ofReal X ^ N)
  have h2 := (ENNReal.summable_toReal h1).mul_left 2
  refine h2.of_nonneg_of_le (fun n => mul_nonneg (Z_nonneg n) (by positivity)) fun n => ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h0 : S03.Z 0 = 0 := by simp [S03.Z]
    rw [h0, zero_mul]; positivity
  · refine le_of_eq ?_
    rw [h.2.2.1 n hn, ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal (by have := Z_nonneg n; linarith), ENNReal.toReal_ofReal X_pos.le, X_pow]
    ring

section
variable (h : S03.E3_2)
include h


theorem sphere_core {w : ℂ} (hw : ‖w‖ ≤ 1/32) :
    sphereSeries w = coreSeries (w * treeSeries w^2) :=
  factorization (z := S03.Z) (c := coreCoefficient) (by simp [S03.Z]) Z_nonneg
    coreCoefficient_nonneg (Z_summable_of h) coreCoefficient_eq hw

/-- The value of the core argument at the positive critical point. -/
def tstar : ℝ := (1/32 : ℝ) * (treeSeries ((1/32 : ℝ) : ℂ)).re^2

theorem core_summable : Summable (fun m => coreCoefficient m * tstar^m) :=
  core_critical (z := S03.Z) (c := coreCoefficient) (by simp [S03.Z]) Z_nonneg
    coreCoefficient_nonneg (Z_summable_of h) coreCoefficient_eq

omit h in
theorem argument_lt {w : ℂ} (hw : ‖w‖ = 1/32) (hne : w ≠ ((1/32 : ℝ) : ℂ)) :
    ‖w * treeSeries w^2‖ < tstar := by
  have h1 := norm_lt_real (w := w) (by rw [hw]; norm_num) (by rwa [hw])
  rw [hw] at h1
  rw [norm_mul, norm_pow, hw, tstar]
  gcongr

theorem core_differentiable : DifferentiableOn ℂ coreSeries (Metric.ball 0 tstar) := by
  refine Complex.differentiableOn_tsum_of_summable_norm (core_summable h) (fun n => by fun_prop)
    Metric.isOpen_ball (fun n v hv => ?_)
  have hv' : ‖v‖ < tstar := by simpa using hv
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (coreCoefficient_nonneg n)]
  gcongr; exact coreCoefficient_nonneg n

theorem G_eq {w : ℂ} (hw : ‖w‖ < 1) : S03.G w = 1 + (1/2) * sphereSeries ((1/32 : ℝ) * w) := by
  have hw' : ‖((1/32 : ℝ) : ℂ) * w‖ ≤ 1/32 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]; linarith
  have hs := (z_summable (z := S03.Z) Z_nonneg (Z_summable_of h) hw').of_norm.hasSum.mul_left (1/2 : ℂ)
  have h1 : HasSum (fun n : ℕ => if n = 0 then (1 : ℂ) else 0) 1 := by
    simpa using hasSum_ite_eq (0 : ℕ) (1 : ℂ)
  rw [S03.G, sphereSeries, ← (h1.add hs).tsum_eq]
  refine tsum_congr fun n => ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h2 : diskCoefficient 2 (2*0) = 1 := h.2.1
    rw [h2]; simp [S03.Z]
  · rw [h.2.2.1 n hn, ENNReal.toReal_ofReal (by have := Z_nonneg n; linarith), X_pow,
      ite_eq_right hn.ne', mul_pow]
    push_cast; ring
end

theorem U3_core_of (h : CriticalFK.S03.E3_2) : CriticalFK.S03.U3_core := by
  have hX : ((X : ℂ))^2 = ((1/32 : ℝ) : ℂ) := by rw [← X_sq]; push_cast; rfl
  refine ⟨treeSeries_differentiable, ?_, ?_, ?_, ?_, ?_⟩
  · intro w hw; exact treeSeries_equation (by simpa using hw)
  · intro w hw
    rw [X_sq] at hw
    exact sphere_core h (by have : ‖w‖ < 1/32 := by simpa using hw
                            exact this.le)
  · rw [hX, X_sq]; exact core_summable h
  · intro w hw hne
    rw [X_sq] at hw hne ⊢
    rw [hX]; exact argument_lt hw hne
  · intro z hz hne
    let g : ℂ → ℂ := fun w => (((1/32 : ℝ) : ℂ) * w) * treeSeries (((1/32 : ℝ) : ℂ) * w)^2
    have hn : ∀ w : ℂ, ‖((1/32 : ℝ) : ℂ) * w‖ = 1/32 * ‖w‖ := fun w => by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
    have hg : DifferentiableOn ℂ g (Metric.ball 0 2) := by
      have h1 : DifferentiableOn ℂ (fun w : ℂ => ((1/32 : ℝ) : ℂ) * w) (Metric.ball 0 2) := by
        fun_prop
      refine h1.mul ((treeSeries_differentiable.comp h1 ?_).pow 2)
      intro w hw
      have hw' : ‖w‖ < 2 := by simpa using hw
      rw [mem_ball_zero_iff, hn]; linarith
    have hO : IsOpen (Metric.ball (0 : ℂ) 2 ∩ g ⁻¹' Metric.ball 0 tstar) :=
      hg.continuousOn.isOpen_inter_preimage Metric.isOpen_ball Metric.isOpen_ball
    have hzO : z ∈ Metric.ball (0 : ℂ) 2 ∩ g ⁻¹' Metric.ball 0 tstar := by
      refine ⟨by rw [mem_ball_zero_iff, hz]; norm_num, ?_⟩
      rw [mem_preimage, mem_ball_zero_iff]
      refine argument_lt (by rw [hn, hz, mul_one]) fun he => hne ?_
      have h0 : ((1/32 : ℝ) : ℂ) ≠ 0 := by norm_num
      exact mul_left_cancel₀ h0 (he.trans (mul_one _).symm)
    obtain ⟨R, hR, hball⟩ := Metric.isOpen_iff.1 hO z hzO
    refine ⟨R, hR, fun w => 1 + (1/2) * coreSeries (g w), ?_, ?_⟩
    · have h1 := (core_differentiable h).comp (hg.mono (fun w hw => (hball hw).1))
        (fun w hw => (hball hw).2)
      exact (h1.const_mul (1/2)).const_add 1
    · intro w _ hw
      rw [G_eq h hw, sphere_core h (by rw [hn]; linarith)]

#print axioms U3_core_of
end CriticalFK.P72
