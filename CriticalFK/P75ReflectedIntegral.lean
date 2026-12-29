import CriticalFK.P75ReflectedSeries
import CriticalFK.P75WeakMoments

noncomputable section
open Real MeasureTheory Filter Set
open scoped Topology BigOperators
namespace CriticalFK.P75
open F10

lemma critical_reflected_integrable (p : ℕ) :
    Integrable (fun z : ℝ × ℝ => diskDensity z.1*(1-π/2*z.1)^p*diskDensity z.2/
      ((π/2)*(z.1+z.2)))
      ((volume.restrict (Ioc (0:ℝ) 1)).prod (volume.restrict (Ioc (0:ℝ) 1))) := by
  have ha : 0 < π/2 := by positivity
  have ha2 : π/2 < 2 := by linarith [pi_lt_four]
  have hi := ((spectral_geometric_integrable ha ha2).1).mul_prod
    (diskDensity_continuous.integrableOn_Ioc (a := (0:ℝ)) (b := 1) (μ := volume))
  apply hi.mono' ((((diskDensity_continuous.measurable.comp measurable_fst).mul
    (by fun_prop)).mul (diskDensity_continuous.measurable.comp measurable_snd)).div
      (by fun_prop)).aestronglyMeasurable
  filter_upwards [ae_unit_square] with z hz
  have hd1 := diskDensity_nonneg ⟨hz.1.1.le,hz.1.2⟩
  have hd2 := diskDensity_nonneg ⟨hz.2.1.le,hz.2.2⟩
  have hb := spectral_base_abs_lt_one ha ha2 hz.1
  have hp : |1-π/2*z.1|^p ≤ 1 := by
    simpa using pow_le_pow_left₀ (abs_nonneg _) hb.le p
  have hg : 0 < 1-|1-π/2*z.1| := sub_pos.mpr hb
  have hden : 1-|1-π/2*z.1| ≤ (π/2)*(z.1+z.2) := by
    nlinarith [le_abs_self (1-π/2*z.1), mul_pos ha hz.2.1]
  dsimp only [Pi.div_apply,Pi.mul_apply,Function.comp_def]
  rw [norm_div, norm_mul,norm_mul,norm_pow,Real.norm_eq_abs,Real.norm_eq_abs,
    Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hd1,abs_of_nonneg hd2,
    abs_of_pos (hg.trans_le hden)]
  calc
    _ ≤ (diskDensity z.1*diskDensity z.2)/(1-|1-π/2*z.1|) :=
      div_le_div₀ (mul_nonneg hd1 hd2) (by nlinarith [mul_nonneg hd1 hd2]) hg hden
    _ = _ := by ring

def wholeReflected (p : ℕ) (z : ℝ × ℝ) : ℝ :=
  zeroDiskDensity z.1*(1-π/2*z.1)^p*zeroDiskDensity z.2/((π/2)*(z.1+z.2))

lemma wholeReflected_indicator (p : ℕ) : wholeReflected p =
    ((Ioc (0:ℝ) 1) ×ˢ (Ioc (0:ℝ) 1)).indicator (fun z : ℝ × ℝ =>
      diskDensity z.1*(1-π/2*z.1)^p*diskDensity z.2/((π/2)*(z.1+z.2))) := by
  funext z
  by_cases hz : z ∈ (Ioc (0:ℝ) 1) ×ˢ (Ioc (0:ℝ) 1)
  · simp only [indicator_of_mem hz,wholeReflected,
      zeroDiskDensity_eq ⟨hz.1.1.le,hz.1.2⟩,zeroDiskDensity_eq ⟨hz.2.1.le,hz.2.2⟩]
  · rw [indicator_of_notMem hz]
    by_cases h1 : zeroDiskDensity z.1 = 0
    · simp [wholeReflected,h1]
    · have h2 : zeroDiskDensity z.2 = 0 := by
        by_contra h2
        exact hz ⟨⟨(zeroDiskDensity_ne_zero_mem h1).1,(zeroDiskDensity_ne_zero_mem h1).2.le⟩,
          ⟨(zeroDiskDensity_ne_zero_mem h2).1,(zeroDiskDensity_ne_zero_mem h2).2.le⟩⟩
      simp [wholeReflected,h2]

lemma wholeReflected_integrable (p : ℕ) : Integrable (wholeReflected p) (volume.prod volume) := by
  have hi := critical_reflected_integrable p
  rw [Measure.prod_restrict] at hi
  rw [wholeReflected_indicator]
  exact IntegrableOn.integrable_indicator hi (measurableSet_Ioc.prod measurableSet_Ioc)

lemma wholeReflected_series (p : ℕ) :
    HasSum (fun n : ℕ × ℕ => (nbKernel n.1 n.2 : ℝ)*
      criticalMoment (p+n.1)*criticalMoment n.2)
      (∫ z : ℝ × ℝ, wholeReflected p z ∂volume.prod volume) := by
  rw [wholeReflected_indicator,integral_indicator (measurableSet_Ioc.prod measurableSet_Ioc),
    ← Measure.prod_restrict]
  exact critical_reflected_series p

lemma wholeReflected_iterated (p : ℕ) :
    (∫ z : ℝ × ℝ, wholeReflected p z ∂volume.prod volume) =
      (2/π)*(∫ u : ℝ, zeroDiskDensity u*(1-π/2*u)^p*reflectedDisk u) := by
  rw [integral_prod _ (wholeReflected_integrable p),← integral_const_mul]
  apply integral_congr_ae
  exact ae_of_all _ fun u => by
    dsimp only [wholeReflected]
    have he (v : ℝ) : zeroDiskDensity u*(1-π/2*u)^p*zeroDiskDensity v/((π/2)*(u+v)) =
        (2/π)*(zeroDiskDensity u*(1-π/2*u)^p)*(zeroDiskDensity v/(v+u)) := by
      simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
      rw [add_comm v u]
      ring
    simp_rw [he]
    rw [integral_const_mul]
    have hv : (∫ v : ℝ, zeroDiskDensity v/(v+u)) = reflectedDisk u := by
      unfold reflectedDisk
      rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
      symm
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro v hv
      have hz : zeroDiskDensity v = 0 := by
        by_contra h
        exact hv (zeroDiskDensity_support h)
      simp [hz]
    rw [hv]
    ring

lemma weighted_reflected_integrable (p : ℕ) :
    Integrable (fun u => zeroDiskDensity u*(1-π/2*u)^p*reflectedDisk u) := by
  have hi := (wholeReflected_integrable p).integral_prod_left.const_mul (π/2)
  apply hi.congr
  exact ae_of_all _ fun u => by
    dsimp only [wholeReflected]
    have he (v : ℝ) : zeroDiskDensity u*(1-π/2*u)^p*zeroDiskDensity v/((π/2)*(u+v)) =
        (2/π)*(zeroDiskDensity u*(1-π/2*u)^p)*(zeroDiskDensity v/(v+u)) := by
      simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
      rw [add_comm v u]
      ring
    simp_rw [he]
    rw [integral_const_mul]
    have hv : (∫ v : ℝ, zeroDiskDensity v/(v+u)) = reflectedDisk u := by
      unfold reflectedDisk
      rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
      symm
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro v hv
      have hz : zeroDiskDensity v = 0 := by
        by_contra h
        exact hv (zeroDiskDensity_support h)
      simp [hz]
    rw [hv]
    field_simp

end CriticalFK.P75
