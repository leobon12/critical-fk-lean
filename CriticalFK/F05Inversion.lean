import CriticalFK.F05FourierBasic
import Mathlib.Analysis.SpecialFunctions.Complex.Log

noncomputable section
open MeasureTheory Filter Set
open scoped Topology Interval

namespace CriticalFK.F05

lemma lattice_mode_integral (a d : ℝ) (ha : 0 < a) (hd : 0 < d) (z : ℤ) :
    (∫ u : ℝ in -(Real.pi * a / d)..Real.pi * a / d,
      phase (u * (d * z / a))) =
      if z = 0 then ((2 * Real.pi * a / d : ℝ) : ℂ) else (0 : ℂ) := by
  by_cases hz : z = 0
  · subst z
    simp [phase]
    push_cast
    ring
  rw [if_neg hz]
  have hzr : (z : ℝ) ≠ 0 := by exact_mod_cast hz
  have hc : ((d * z / a : ℝ) : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr (div_ne_zero (mul_ne_zero hd.ne' hzr) ha.ne'))
      Complex.I_ne_zero
  have heq : (fun u : ℝ => phase (u * (d * z / a))) =
      (fun u : ℝ => Complex.exp ((((d * z / a : ℝ) : ℂ) * Complex.I) * u)) := by
    ext u
    unfold phase
    congr 1
    push_cast
    ring
  rw [heq, integral_exp_mul_complex hc]
  have he : Complex.exp ((((d * z / a : ℝ) : ℂ) * Complex.I) * (Real.pi * a / d)) =
      Complex.exp ((((d * z / a : ℝ) : ℂ) * Complex.I) * -(Real.pi * a / d)) := by
    apply Complex.exp_eq_exp_iff_exists_int.mpr
    refine ⟨z, ?_⟩
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr ha.ne', Complex.ofReal_ne_zero.mpr hd.ne']
    <;> ring
  simpa only [Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_mul] using
    (show (Complex.exp ((((d * z / a : ℝ) : ℂ) * Complex.I) * (Real.pi * a / d)) -
      Complex.exp ((((d * z / a : ℝ) : ℂ) * Complex.I) * -(Real.pi * a / d))) /
      (((d * z / a : ℝ) : ℂ) * Complex.I) = 0 by rw [he, sub_self, zero_div])

lemma lattice_integral (p : PMF ℤ) (b d k : ℤ) (a : ℝ)
    (hd : 0 < d) (ha : 0 < a) (hp : OnLattice p b d)
    (hk : ∃ z : ℤ, k = b + d * z) :
    (∫ u : ℝ in -(Real.pi * a / d)..Real.pi * a / d,
      phase (-u * ((k : ℝ) / a)) * characteristic p (u / a)) =
      (atom p k * (2 * Real.pi * a / d) : ℝ) := by
  let F : ℤ → ℝ → ℂ := fun j u => (atom p j : ℂ) * phase (u * ((j - k : ℤ) : ℝ) / a)
  have hF (j : ℤ) : Continuous (F j) := by
    apply continuous_const.mul
    exact continuous_phase.comp ((continuous_id.mul continuous_const).div_const a)
  have hFn (j : ℤ) (u : ℝ) : ‖F j u‖ = atom p j := norm_atom_phase _ _ _
  have hFs (u : ℝ) : Summable (fun j => F j u) :=
    (summable_atom p).of_norm_bounded (fun j => (hFn j u).le)
  have hs := intervalIntegral.hasSum_integral_of_dominated_convergence
    (a := -(Real.pi * a / d)) (b := Real.pi * a / d)
    (fun j (_ : ℝ) => atom p j)
    (fun j => (hF j).aestronglyMeasurable)
    (fun j => Filter.Eventually.of_forall (fun u _ => (hFn j u).le))
    (Filter.Eventually.of_forall (fun _ _ => summable_atom p))
    (show IntervalIntegrable (fun _ : ℝ => ∑' j, atom p j) volume
      (-(Real.pi * a / d)) (Real.pi * a / d) from intervalIntegrable_const)
    (Filter.Eventually.of_forall (fun u _ => (hFs u).hasSum))
  have hsum (u : ℝ) : ∑' j, F j u =
      phase (-u * ((k : ℝ) / a)) * characteristic p (u / a) := by
    rw [characteristic, ← tsum_mul_left]
    apply tsum_congr
    intro j
    dsimp [F]
    rw [mul_left_comm, ← phase_add]
    congr 2
    push_cast
    ring
  rw [← funext hsum, ← hs.tsum_eq]
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  have hterm (j : ℤ) :
      (∫ u : ℝ in -(Real.pi * a / d)..Real.pi * a / d, F j u) =
      if j = k then ((atom p k * (2 * Real.pi * a / d) : ℝ) : ℂ) else (0 : ℂ) := by
    by_cases hj : j = k
    · subst j
      simp [F, phase]
      push_cast
      ring
    rw [if_neg hj]
    by_cases hjp : p j = 0
    · simp [F, atom, hjp]
    obtain ⟨zj, hzj⟩ := hp j hjp
    obtain ⟨zk, hzk⟩ := hk
    have hdif : j - k = d * (zj - zk) := by rw [hzj, hzk]; ring
    have hz : zj - zk ≠ 0 := by
      intro hz
      have : j - k = 0 := by rw [hdif, hz, mul_zero]
      exact hj (sub_eq_zero.mp this)
    have heq : F j = fun u : ℝ => (atom p j : ℂ) * phase (u * ((d : ℝ) * ((zj - zk : ℤ) : ℝ) / a)) := by
      ext u
      dsimp [F]
      rw [hdif]
      congr 2
      push_cast
      ring
    rw [heq, intervalIntegral.integral_const_mul, lattice_mode_integral a d ha hd', if_neg hz,
      mul_zero]
  simp_rw [hterm]
  simp

theorem lattice_fourier_inversion (p : PMF ℤ) (b d : ℤ) (a : ℝ)
    (hd : 0 < d) (ha : 0 < a) (hp : OnLattice p b d)
    (k : ℤ) (hk : ∃ z : ℤ, k = b + d * z) :
    inverseFourier (truncatedCharacteristic p a d) ((k : ℝ) / a) =
      (a / d * atom p k : ℝ) := by
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  have hR : 0 ≤ Real.pi * a / d := by positivity
  have hi : (∫ u : ℝ, phase (-u * ((k : ℝ) / a)) *
      truncatedCharacteristic p a d u) =
      ∫ u : ℝ in -(Real.pi * a / d)..Real.pi * a / d,
        phase (-u * ((k : ℝ) / a)) * characteristic p (u / a) := by
    have heq : (fun u : ℝ => phase (-u * ((k : ℝ) / a)) *
        truncatedCharacteristic p a d u) =
        (window a d).indicator (fun u => phase (-u * ((k : ℝ) / a)) *
          characteristic p (u / a)) := by
      ext u
      by_cases hu : u ∈ window a d <;> simp [truncatedCharacteristic, hu]
    rw [heq, window, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith : -(Real.pi * a / d) ≤ Real.pi * a / d)]
  rw [inverseFourier, hi, lattice_integral p b d k a hd ha hp hk]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast
  field_simp
  <;> ring

#print axioms lattice_fourier_inversion

end CriticalFK.F05
