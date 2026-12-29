import CriticalFK.P75SpectralMass
import CriticalFK.P76KernelSeries
import Mathlib.MeasureTheory.Integral.Prod

noncomputable section
open Real MeasureTheory Filter Set
open scoped Topology BigOperators
namespace CriticalFK.P75
open F10

lemma hasSum_kernel_majorant {r : ℝ} (hr : 0 ≤ r) (hr1 : r < 1) :
    HasSum (fun z : ℕ × ℕ => (nbKernel z.1 z.2 : ℝ)*r^z.1) (1/(1-r)) := by
  have hs := P76.summable_kernel_majorant hr hr1
  suffices he : (∑' z : ℕ × ℕ, (nbKernel z.1 z.2 : ℝ)*r^z.1) = 1/(1-r) by
    rw [← he]
    exact hs.hasSum
  rw [hs.tsum_prod]
  have he (k : ℕ) : (∑' l, (nbKernel k l : ℝ)*r^k) = r^k := by
    simpa using ((P76.hasSum_nbKernel_row k).mul_right (r^k)).tsum_eq
  simp_rw [he]
  simpa only [one_div] using (hasSum_geometric_of_lt_one hr hr1).tsum_eq

lemma ae_unit_square : ∀ᵐ z : ℝ × ℝ ∂(volume.restrict (Ioc (0:ℝ) 1)).prod
    (volume.restrict (Ioc (0:ℝ) 1)), z.1 ∈ Ioc (0:ℝ) 1 ∧ z.2 ∈ Ioc (0:ℝ) 1 := by
  rw [Measure.prod_restrict]
  exact ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)

/-- Absolute domination uses a single geometric denominator, which is
integrable even though the critical support reaches spectral value one. -/
theorem critical_reflected_series (p : ℕ) :
    HasSum (fun n : ℕ × ℕ => (nbKernel n.1 n.2 : ℝ)*
      criticalMoment (p+n.1)*criticalMoment n.2)
      (∫ z : ℝ × ℝ, diskDensity z.1*(1-π/2*z.1)^p*diskDensity z.2 /
        ((π/2)*(z.1+z.2))
        ∂(volume.restrict (Ioc (0:ℝ) 1)).prod (volume.restrict (Ioc (0:ℝ) 1))) := by
  let μ := volume.restrict (Ioc (0:ℝ) 1)
  let P := fun u : ℝ => 1-π/2*u
  let F := fun (n : ℕ × ℕ) (z : ℝ × ℝ) =>
    (nbKernel n.1 n.2 : ℝ)*((diskDensity z.1*P z.1^(p+n.1))*(diskDensity z.2*P z.2^n.2))
  let B := fun (n : ℕ × ℕ) (z : ℝ × ℝ) =>
    ((nbKernel n.1 n.2 : ℝ)*|P z.1|^n.1)*(diskDensity z.1*diskDensity z.2)
  have ha : 0 < π/2 := by positivity
  have ha2 : π/2 < 2 := by linarith [pi_lt_four]
  have hP (u : ℝ) (hu : u ∈ Ioc (0:ℝ) 1) : |P u| < 1 := spectral_base_abs_lt_one ha ha2 hu
  have hB (z : ℝ × ℝ) (hz : z.1 ∈ Ioc (0:ℝ) 1 ∧ z.2 ∈ Ioc (0:ℝ) 1) :
      HasSum (fun n => B n z) ((diskDensity z.1/(1-|P z.1|))*diskDensity z.2) := by
    convert! (hasSum_kernel_majorant (abs_nonneg _) (hP z.1 hz.1)).mul_right
      (diskDensity z.1*diskDensity z.2) using 1
    ring
  have hbi : Integrable (fun z : ℝ × ℝ => ∑' n, B n z) (μ.prod μ) := by
    have hi := ((spectral_geometric_integrable ha ha2).1).mul_prod
      (diskDensity_continuous.integrableOn_Ioc : Integrable diskDensity μ)
    apply hi.congr
    filter_upwards [ae_unit_square] with z hz
    exact (hB z hz).tsum_eq.symm
  have hs := hasSum_integral_of_dominated_convergence (μ := μ.prod μ) (F := F)
    (f := fun z => diskDensity z.1*P z.1^p*diskDensity z.2/((π/2)*(z.1+z.2))) B
    (fun n => by
      dsimp [F,P]
      exact (continuous_const.mul
        (((diskDensity_continuous.comp continuous_fst).mul (by fun_prop)).mul
          ((diskDensity_continuous.comp continuous_snd).mul (by fun_prop)))).aestronglyMeasurable)
    (fun n => by
      filter_upwards [ae_unit_square] with z hz
      have hd1 := diskDensity_nonneg ⟨hz.1.1.le,hz.1.2⟩
      have hd2 := diskDensity_nonneg ⟨hz.2.1.le,hz.2.2⟩
      have hp : ‖P z.1^p*diskDensity z.1*diskDensity z.2‖ ≤ diskDensity z.1*diskDensity z.2 := by
        rw [norm_mul,norm_mul,norm_pow,Real.norm_eq_abs,Real.norm_eq_abs,Real.norm_eq_abs,
          abs_of_nonneg hd1,abs_of_nonneg hd2]
        have hpow : |P z.1|^p ≤ 1 := by
          simpa using pow_le_pow_left₀ (abs_nonneg _) (hP z.1 hz.1).le p
        nlinarith [mul_nonneg hd1 hd2]
      have he : F n z = ((nbKernel n.1 n.2 : ℝ)*P z.1^n.1*P z.2^n.2)*
          (P z.1^p*diskDensity z.1*diskDensity z.2) := by dsimp [F]; rw [pow_add]; ring
      rw [he,norm_mul]
      exact mul_le_mul (P76.kernel_term_norm_le le_rfl (hP z.2 hz.2).le _ _) hp
        (norm_nonneg _) (mul_nonneg (NNReal.coe_nonneg _) (pow_nonneg (abs_nonneg _) _)))
    (by filter_upwards [ae_unit_square] with z hz; exact (hB z hz).summable)
    hbi
    (by
      filter_upwards [ae_unit_square] with z hz
      have h := (P76.hasSum_kernel_series (hP z.1 hz.1) (hP z.2 hz.2)).mul_right
        (P z.1^p*diskDensity z.1*diskDensity z.2)
      convert! h using 1
      · funext n
        dsimp [F]
        rw [pow_add]
        ring
      · dsimp [P]
        congr 1 <;> ring)
  have he (n : ℕ × ℕ) : (∫ z, F n z ∂μ.prod μ) =
      (nbKernel n.1 n.2 : ℝ)*criticalMoment (p+n.1)*criticalMoment n.2 := by
    dsimp [F, criticalMoment, μ, P]
    rw [integral_const_mul, integral_prod_mul
      (fun u : ℝ => diskDensity u*(1-π/2*u)^(p+n.1))
      (fun u : ℝ => diskDensity u*(1-π/2*u)^n.2),
      intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one]
    ring
  simpa only [he] using hs

end CriticalFK.P75
