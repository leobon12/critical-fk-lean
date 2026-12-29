import CriticalFK.P75PVKernel
import CriticalFK.P75DensityModulus
import CriticalFK.F03PVAlgebra

noncomputable section
open Real MeasureTheory Filter Set
open scoped Topology
namespace CriticalFK.P75

lemma fullTruncatedHilbert_interval {f : ℝ → ℝ} (hf : Integrable f)
    (hsupp : Function.support f ⊆ Icc 0 1)
    {t ε : ℝ} (ht : t ∈ Ioo 0 1) (hε : 0 < ε)
    (hεt : ε < t) (hε1 : ε < 1-t) :
    fullTruncatedHilbert f t ε = F03.truncatedHilbert 0 1 f t ε := by
  let F := fun x => cutReciprocal ε (x-t)*f x
  have hF : Integrable F := integrable_cutReciprocal_mul hf hε t
  have hall : fullTruncatedHilbert f t ε = ∫ x in (0:ℝ)..1, F x := by
    rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
      have hz : f x = 0 := by
        by_contra h
        exact hx (hsupp h)
      simp [F,hz])).symm
  have hi (a b : ℝ) : IntervalIntegrable F volume a b := hF.intervalIntegrable
  have hsplit : (∫ x in (0:ℝ)..1, F x) =
      (∫ x in 0..t-ε, F x)+(∫ x in t-ε..t+ε, F x)+(∫ x in t+ε..1, F x) := by
    rw [intervalIntegral.integral_add_adjacent_intervals (hi 0 (t-ε)) (hi (t-ε) (t+ε)),
      intervalIntegral.integral_add_adjacent_intervals (hi 0 (t+ε)) (hi (t+ε) 1)]
  have hleft : (∫ x in 0..t-ε, F x) = ∫ x in 0..t-ε, f x/(x-t) := by
    apply intervalIntegral.integral_congr_Ioo_of_le (by linarith)
    intro x hx
    have hd : ε ≤ |x-t| := by
      rw [abs_of_neg (by linarith [hx.2] : x-t < 0)]
      linarith [hx.2]
    simp [F,cutReciprocal,hd,div_eq_mul_inv,mul_comm]
  have hright : (∫ x in t+ε..1, F x) = ∫ x in t+ε..1, f x/(x-t) := by
    apply intervalIntegral.integral_congr_Ioo_of_le (by linarith)
    intro x hx
    have hd : ε ≤ |x-t| := by
      rw [abs_of_pos (by linarith [hx.1] : 0 < x-t)]
      linarith [hx.1]
    simp [F,cutReciprocal,hd,div_eq_mul_inv,mul_comm]
  have hmiddle : (∫ x in t-ε..t+ε, F x) = 0 := by
    calc
      _ = ∫ x in t-ε..t+ε, (0:ℝ) := by
        apply intervalIntegral.integral_congr_Ioo_of_le (by linarith)
        intro x hx
        have hd : ¬ ε ≤ |x-t| := by
          rw [not_le, abs_lt]
          constructor <;> linarith [hx.1,hx.2]
        simp [F,cutReciprocal,hd]
      _ = 0 := by simp
  rw [hall, hsplit, hleft, hright, hmiddle, add_zero]
  rfl

lemma zeroExtendedDensity_eq_inversion {x : ℝ} (hx : x ∈ Icc 0 1) :
    zeroExtendedDensity x = π^2*F03.inversionDensity 0 1 x := by
  rw [zeroExtendedDensity_eq hx]
  rcases eq_or_lt_of_le hx.1 with hx0 | hx0
  · subst x
    simp [criticalUnitDensity_endpoints.1, F03.inversionDensity, F03.cutRoot]
  rcases eq_or_lt_of_le hx.2 with hx1 | hx1
  · subst x
    simp [criticalUnitDensity_endpoints.2, F03.inversionDensity, F03.cutRoot]
  have hs := sqrt_pos.mpr hx0
  have hs1 : sqrt x < 1 := by nlinarith [sq_sqrt hx0.le]
  have h := critical_inversionDensity (b := 1) zero_lt_one hs hs1
  simp only [one_pow, one_mul, sq_sqrt hx0.le] at h
  rw [h]
  unfold criticalUnitDensity F10.diskLogKernel
  rw [sq_sqrt hx0.le, log_div (by positivity) hs.ne']
  field_simp

theorem zeroExtendedDensity_hilbert {t : ℝ} (ht : t ∈ Ioo 0 1) :
    Tendsto (fullTruncatedHilbert zeroExtendedDensity t) (𝓝[>] 0)
      (𝓝 (π-π^2*sqrt t/2)) := by
  have h := F03.hilbert_const_mul (π^2) (critical_inversionDensity_hilbert t ht)
  have he : π^2*((2/π-sqrt t)/2) = π-π^2*sqrt t/2 := by field_simp
  rw [he] at h
  have h' := F03.hilbert_congr ht (fun x hx => zeroExtendedDensity_eq_inversion hx) h
  apply h'.congr'
  filter_upwards [self_mem_nhdsWithin,
    (eventually_lt_nhds ht.1).filter_mono nhdsWithin_le_nhds,
    (eventually_lt_nhds (sub_pos.mpr ht.2)).filter_mono nhdsWithin_le_nhds]
      with ε hε hεt hε1
  exact (fullTruncatedHilbert_interval zeroExtendedDensity_integrable
    zeroExtendedDensity_support ht hε hεt hε1).symm

theorem zeroExtendedDensity_hilbert_bound {t ε : ℝ}
    (ht : t ∈ Icc 0 1) (hε : 0 < ε) :
    |fullTruncatedHilbert zeroExtendedDensity t ε| ≤ 5 * ∫ s : ℝ, pvMajorant s :=
  fullTruncatedHilbert_bound zeroExtendedDensity_integrable zeroExtendedDensity_support
    (by norm_num) zeroExtendedDensity_modulus ht hε

end CriticalFK.P75
