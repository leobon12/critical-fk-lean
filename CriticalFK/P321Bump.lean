import CriticalFK.S01DefsCylinder
import MoT.S03J1B
import MoT.S08KC
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-! P321, part 1: a smooth direction with angular mean zero, supported outside a given disk, and the
Cameron–Martin theorem for the lateral field in this direction. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical Real
namespace CriticalFK.P321
open S01

/-- The direction `b(|z|²) Re z`. -/
def bumpFun (L : ℝ) (z : ℂ) : ℝ :=
  (⟨1 / 2, 1, by norm_num, by norm_num⟩ : ContDiffBump (L + 2)) (‖z‖ ^ 2) * z.re

theorem bumpFun_zero {L : ℝ} {z : ℂ} (hz : ‖z‖ ^ 2 ≤ L + 1 ∨ L + 3 ≤ ‖z‖ ^ 2) :
    bumpFun L z = 0 := by
  unfold bumpFun
  rw [ContDiffBump.zero_of_le_dist, zero_mul]
  rw [Real.dist_eq]
  show (1 : ℝ) ≤ _
  rcases hz with h | h
  · rw [abs_of_nonpos (by linarith)]; linarith
  · rw [abs_of_nonneg (by linarith)]; linarith

theorem bumpFun_smooth (L : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (bumpFun L) :=
  ((ContDiffBump.contDiff _).comp (contDiff_norm_sq ℝ)).mul Complex.reCLM.contDiff

theorem bumpFun_compact (L : ℝ) : HasCompactSupport (bumpFun L) := by
  refine HasCompactSupport.intro (isCompact_closedBall (0 : ℂ) (|L| + 3)) fun z hz => ?_
  rw [Metric.mem_closedBall, dist_zero_right, not_le] at hz
  refine bumpFun_zero (Or.inr ?_)
  nlinarith [le_abs_self L, abs_nonneg L]

/-- The direction as a test function on the plane. -/
def bump (L : ℝ) : PlaneTest where
  toFun := bumpFun L
  contDiff' := bumpFun_smooth L
  hasCompactSupport' := bumpFun_compact L
  tsupport_subset' := fun _ _ => trivial

theorem bump_apply (L : ℝ) (z : ℂ) : bump L z = bumpFun L z := rfl

theorem bump_ne {L : ℝ} (hL : 0 ≤ L) : ∃ z, bump L z ≠ 0 := by
  refine ⟨(Real.sqrt (L + 2) : ℂ), ?_⟩
  have hs : 0 < Real.sqrt (L + 2) := Real.sqrt_pos.2 (by linarith)
  rw [bump_apply, bumpFun, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    Real.sq_sqrt (by linarith), ContDiffBump.one_of_mem_closedBall, one_mul, Complex.ofReal_re]
  · exact hs.ne'
  · exact Metric.mem_closedBall_self (by norm_num)

theorem bump_mean (L : ℝ) : ∀ r > 0, ∫ θ in (0 : ℝ)..2 * π, bump L (circleMap 0 r θ) = 0 := by
  intro r _
  simp only [bump_apply, bumpFun, norm_circleMap_zero, sq_abs]
  have e : ∀ θ : ℝ, (circleMap 0 r θ).re = r * Real.cos θ := fun θ => by
    simp [circleMap, Complex.exp_ofReal_mul_I_re]
  simp [e]

theorem lateralLaw_gauss : MoT.IsGaussField ⊤ MoT.latC lateralLaw := MoT.S08K.lat_gauss

/-- Cameron–Martin for the lateral field: only the null sets are needed. -/
theorem lateral_shift (L u : ℝ) :
    lateralLaw.map (fun Y => Y + regular ⊤ (fun z => u * bump L z)) ≪ lateralLaw := by
  have h0 : ∀ r > 0, ∫ θ in (0 : ℝ)..2 * π, (u • bump L) (circleMap 0 r θ) = 0 := by
    intro r hr
    have h := bump_mean L r hr
    change ∫ θ in (0 : ℝ)..2 * π, u * bump L (circleMap 0 r θ) = 0
    rw [intervalIntegral.integral_const_mul, h, mul_zero]
  have hne : ∀ᵐ z : ℂ, z ≠ 0 := measure_eq_zero_iff_ae_notMem.1 (measure_singleton (0 : ℂ))
  have H := MoT.S03J1.shift_gauss (MoT.S03J1.ker_latC ⊤) lateralLaw_gauss (u • bump L) 0
    (hne.mono fun z hz _ => by rw [sub_zero]; exact MoT.S03J1.pot_latC _ h0 hz)
  have e : (fun Y : PlaneField => Y + regular ⊤ (fun z => u * bump L z)) =
      fun Y => Y + regular ⊤ (fun z => (u • bump L) z - 0) := by
    simp only [sub_zero]; rfl
  rw [e, H]
  exact withDensity_absolutelyContinuous _ _

end CriticalFK.P321
