import CriticalFK.P75WeakHilbert
import CriticalFK.P75DiskDensityPV
import CriticalFK.P76PVSymmetry

noncomputable section
open Real MeasureTheory Filter Set
open scoped Topology BigOperators
namespace CriticalFK.P75

def wholeMoment (a : ℝ) (p : ℕ) : ℝ :=
  ∫ u : ℝ, zeroDiskDensity u*(1-a*u)^p

lemma wholeMoment_integrable (a : ℝ) (p : ℕ) :
    Integrable (fun u => zeroDiskDensity u*(1-a*u)^p) := by
  apply (zeroDiskDensity_continuous.mul (by fun_prop)).integrable_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact isCompact_Icc
  intro u hu
  exact zeroDiskDensity_support (left_ne_zero_of_mul hu)

lemma wholeMoment_eq (p : ℕ) : wholeMoment (π/2) p = F10.criticalMoment p := by
  unfold wholeMoment F10.criticalMoment
  rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
  calc
    _ = ∫ u in Icc (0:ℝ) 1, zeroDiskDensity u*(1-π/2*u)^p := by
      symm
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro u hu
      have hz : zeroDiskDensity u = 0 := by
        by_contra h
        exact hu (zeroDiskDensity_support h)
      simp [hz]
    _ = _ := setIntegral_congr_fun measurableSet_Icc (fun u hu => by rw [zeroDiskDensity_eq hu])

lemma affine_power_divided {a x y : ℝ} (hxy : x ≠ y) (p : ℕ) :
    ((1-a*x)^p-(1-a*y)^p)/(y-x) =
      a*∑ i ∈ Finset.range p, (1-a*x)^i*(1-a*y)^(p-1-i) := by
  apply (div_eq_iff (sub_ne_zero.mpr hxy.symm)).mpr
  have h := geom_sum₂_mul (1-a*x) (1-a*y) p
  linear_combination -h

lemma momentPair_integrable (a : ℝ) (p : ℕ) :
    Integrable (fun z : ℝ × ℝ =>
      (zeroDiskDensity z.1*(1-a*z.1)^p*zeroDiskDensity z.2-
        zeroDiskDensity z.1*(zeroDiskDensity z.2*(1-a*z.2)^p))/(z.2-z.1))
      (volume.prod volume) := by
  have h : Integrable (fun z : ℝ × ℝ =>
      a*∑ i ∈ Finset.range p,
        (zeroDiskDensity z.1*(1-a*z.1)^i)*(zeroDiskDensity z.2*(1-a*z.2)^(p-1-i)))
      (volume.prod volume) :=
    (integrable_finsetSum _ (fun i _ =>
      (wholeMoment_integrable a i).mul_prod (wholeMoment_integrable a (p-1-i)))).const_mul a
  apply h.congr
  filter_upwards [P76.ae_pair_ne volume] with z hz
  have he := affine_power_divided (a := a) hz p
  calc
    _ = (a*∑ i ∈ Finset.range p, (1-a*z.1)^i*(1-a*z.2)^(p-1-i))*
        (zeroDiskDensity z.1*zeroDiskDensity z.2) := by
      simp only [Finset.sum_mul,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = _ := by rw [← he]; ring

lemma momentPair_integral (a : ℝ) (p : ℕ) :
    (∫ z : ℝ × ℝ,
      (zeroDiskDensity z.1*(1-a*z.1)^p*zeroDiskDensity z.2-
        zeroDiskDensity z.1*(zeroDiskDensity z.2*(1-a*z.2)^p))/(z.2-z.1)
      ∂volume.prod volume) =
      a*∑ i ∈ Finset.range p, wholeMoment a i*wholeMoment a (p-1-i) := by
  have he : (fun z : ℝ × ℝ =>
      (zeroDiskDensity z.1*(1-a*z.1)^p*zeroDiskDensity z.2-
        zeroDiskDensity z.1*(zeroDiskDensity z.2*(1-a*z.2)^p))/(z.2-z.1)) =ᵐ[volume.prod volume]
      (fun z => a*∑ i ∈ Finset.range p,
        (zeroDiskDensity z.1*(1-a*z.1)^i)*(zeroDiskDensity z.2*(1-a*z.2)^(p-1-i))) := by
    filter_upwards [P76.ae_pair_ne volume] with z hz
    have hh := affine_power_divided (a := a) hz p
    calc
      _ = (((1-a*z.1)^p-(1-a*z.2)^p)/(z.2-z.1))*
          (zeroDiskDensity z.1*zeroDiskDensity z.2) := by ring
      _ = _ := by
        rw [hh]
        simp only [Finset.sum_mul,Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring
  rw [integral_congr_ae he, integral_const_mul,
    integral_finsetSum _ (fun i _ =>
      (wholeMoment_integrable a i).mul_prod (wholeMoment_integrable a (p-1-i)))]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  exact integral_prod_mul (fun u => zeroDiskDensity u*(1-a*u)^i)
    (fun u => zeroDiskDensity u*(1-a*u)^(p-1-i))

theorem critical_weak_moment (p : ℕ) :
    2*(∫ u : ℝ, zeroDiskDensity u*(1-π/2*u)^p*
      (2*π-π^2*u-reflectedDisk u)) =
      (π/2)*∑ i ∈ Finset.range p, F10.criticalMoment i*F10.criticalMoment (p-1-i) := by
  have h := weakHilbert zeroDiskDensity_integrable (wholeMoment_integrable (π/2) p)
    (C := 20*∫ s : ℝ, pvMajorant s)
    (fun u ε hu hε => fullTruncatedHilbert_bound zeroDiskDensity_integrable
      zeroDiskDensity_support (by norm_num) zeroDiskDensity_modulus
      (zeroDiskDensity_support (left_ne_zero_of_mul hu)) hε)
    (ae_of_all _ fun u hu => zeroDiskDensity_hilbert
      (zeroDiskDensity_ne_zero_mem (left_ne_zero_of_mul hu))) (momentPair_integrable (π/2) p)
  rw [momentPair_integral] at h
  simpa only [wholeMoment_eq] using h

end CriticalFK.P75
