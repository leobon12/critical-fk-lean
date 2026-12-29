import CriticalFK.P81Threshold
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! The Boltzmann disk: total mass and the Laplace transform of its volume. -/
noncomputable section
open Real MeasureTheory Filter Set
open scoped Topology ENNReal

namespace CriticalFK.P81
open S03

lemma lintegral_disk (p : ℕ) (x : ℝ) (g : Disk p → ℝ≥0∞) :
    (∫⁻ D, g D ∂boltzmannDisk p x) = (diskPartition p x)⁻¹*∑' D, diskWeight x D*g D := by
  unfold boltzmannDisk
  rw [lintegral_smul_measure, lintegral_sum_measure, smul_eq_mul]
  congr 1
  apply tsum_congr
  intro D
  rw [lintegral_smul_measure, lintegral_dirac, smul_eq_mul]

theorem disk_probability (h : CriticalFK.S03.U3_criticalDisk) (p : ℕ) :
    IsProbabilityMeasure (criticalDisk p) := by
  constructor
  have h1 := lintegral_disk p X (fun _ => 1)
  simp only [lintegral_one, mul_one] at h1
  exact h1.trans (ENNReal.inv_mul_cancel (h.1 p).1.ne' (h.1 p).2.1)

lemma weight_tilt (lam : ℝ) (p : ℕ) (D : Disk p) :
    diskWeight X D*ENNReal.ofReal (exp (-(lam*(v p*diskVolume D)))) =
      diskWeight (nearCritical lam p) D := by
  have he : exp (-(lam*(v p*diskVolume D))) = exp (-lam*v p)^diskVolume D := by
    rw [← exp_nat_mul]; congr 1; ring
  unfold diskWeight nearCritical
  rw [he, ENNReal.ofReal_mul P77.X_pos.le, mul_pow, ENNReal.ofReal_pow (exp_pos _).le, mul_assoc]

/-- The Laplace transform of the scaled volume is a ratio of disk sums. -/
theorem volume_laplace (lam : ℝ) (p : ℕ) :
    (∫ y, exp (-(lam*y)) ∂scaledVolumeLaw p (v p)) = F p (nearCritical lam p)/F p X := by
  unfold scaledVolumeLaw
  rw [integral_map (measurable_of_countable _).aemeasurable (by fun_prop),
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun D => (exp_pos _).le)
      (measurable_of_countable _).aestronglyMeasurable]
  unfold criticalDisk
  rw [lintegral_disk]
  simp only [weight_tilt]
  rw [ENNReal.toReal_mul, ENNReal.toReal_inv]
  change (F p X)⁻¹*F p (nearCritical lam p) = _
  ring

theorem scaled_nonneg (p : ℕ) : ∀ᵐ y ∂scaledVolumeLaw p (v p), 0 ≤ y := by
  unfold scaledVolumeLaw
  rw [ae_map_iff (measurable_of_countable _).aemeasurable measurableSet_Ici]
  refine Eventually.of_forall fun D => ?_
  have : 0 ≤ v p := by unfold v; positivity
  positivity

end CriticalFK.P81
