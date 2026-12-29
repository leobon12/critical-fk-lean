import CriticalFK.F10KernelEquation

/-! Identification of the spectral candidate with the recursively defined disk law. -/
noncomputable section
open Filter
open scoped NNReal ENNReal BigOperators Topology
namespace CriticalFK.F10

theorem spectralStep_sum : (∑' p, diskStep spectralCoeff p) = 2 := by
  rw [diskStep_sum, spectralCoeff_sum]
  have h := congrArg (fun x : ℝ≥0 => (x : ℝ≥0∞))
    (show (1 : ℝ≥0) + (1 / 4) * (2 * 2) = 2 by norm_num)
  simpa only [ENNReal.coe_add, ENNReal.coe_mul, ENNReal.coe_div',
    ENNReal.coe_one, ENNReal.coe_ofNat] using h

theorem spectralStep_ne_top (p : ℕ) : diskStep spectralCoeff p ≠ ⊤ :=
  ENNReal.ne_top_of_tsum_ne_top (by rw [spectralStep_sum]; norm_num) p

theorem spectralStep_toReal (p : ℕ) :
    (diskStep spectralCoeff (p + 1)).toReal =
      (1 / 8) * spectralBridge p + (1 / 4) * spectralFace p := by
  have he : diskStep spectralCoeff (p + 1) =
      (1 / 8) * (∑ k ∈ Finset.range p, spectralCoeff k * spectralCoeff (p - 1 - k)) +
      (1 / 4) * ∑' a : ℕ × ℕ,
        (nbKernel a.1 a.2 : ℝ≥0∞) * spectralCoeff a.2 * spectralCoeff (p + a.1) := by
    rw [ENNReal.tsum_prod']
    simp only [diskStep, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
      Nat.add_sub_cancel, show p + 1 - 2 = p - 1 by omega,
      show ∀ k : ℕ, p + 1 + k - 1 = p + k by omega, coe_nbKernel]
  have hc (n : ℕ) : spectralCoeff n ≠ ⊤ := by simp [spectralCoeff]
  have hb : (∑ k ∈ Finset.range p, spectralCoeff k * spectralCoeff (p - 1 - k)) ≠ ⊤ := by
    exact ENNReal.sum_ne_top.mpr (fun k _ => ENNReal.mul_ne_top (hc k) (hc _))
  have hf := spectralFace_ennreal_ne_top p
  rw [he, ENNReal.toReal_add (by finiteness) (by finiteness),
    ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_sum (fun k _ => ENNReal.mul_ne_top (hc k) (hc _)), spectralFace_toReal]
  simp only [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat,
    ENNReal.toReal_mul, spectralCoeff_toReal, spectralBridge]

def spectralDefect (p : ℕ) : ℝ :=
  criticalMoment (p + 1) - (diskStep spectralCoeff (p + 1)).toReal

theorem spectralDefect_succ (p : ℕ) : spectralDefect (p + 1) = spectralDefect p := by
  have h := diskLoopCoefficient_difference p
  simp only [spectralDefect, spectralStep_toReal]
  rw [show p + 1 + 1 = p + 2 by omega]
  linarith

theorem spectralDefect_constant (n : ℕ) : spectralDefect n = spectralDefect 0 := by
  induction n with
  | zero => rfl
  | succ n ih => exact (spectralDefect_succ n).trans ih

theorem spectralStep_summable_toReal : Summable (fun n => (diskStep spectralCoeff n).toReal) := by
  apply ENNReal.summable_toReal
  rw [spectralStep_sum]
  norm_num

theorem spectralDefect_summable : Summable spectralDefect := by
  have hf : Summable (fun n : ℕ => criticalMoment (n + 1)) :=
    (summable_nat_add_iff (f := criticalMoment) 1).mpr criticalMoment_hasSum.summable
  have hg : Summable (fun n : ℕ => (diskStep spectralCoeff (n + 1)).toReal) :=
    (summable_nat_add_iff (f := fun n => (diskStep spectralCoeff n).toReal) 1).mpr
      spectralStep_summable_toReal
  change Summable (fun n => criticalMoment (n + 1) - (diskStep spectralCoeff (n + 1)).toReal)
  exact Summable.sub hf hg

theorem spectralDefect_zero (p : ℕ) : spectralDefect p = 0 := by
  have hc : Summable (fun _ : ℕ => spectralDefect 0) :=
    spectralDefect_summable.congr spectralDefect_constant
  have hz : spectralDefect 0 = 0 :=
    (summable_const_iff (spectralDefect 0)).mp hc
  exact (spectralDefect_constant p).trans hz

theorem spectralCoeff_fixed : diskStep spectralCoeff = spectralCoeff := by
  funext p
  cases p with
  | zero => simp [diskStep, spectralCoeff_zero]
  | succ p =>
    apply (ENNReal.toReal_eq_toReal_iff' (spectralStep_ne_top (p + 1))
      (by simp [spectralCoeff])).mp
    rw [spectralCoeff_toReal]
    have h := spectralDefect_zero p
    unfold spectralDefect at h
    linarith

theorem spectralCoeff_eq_diskCoeff : spectralCoeff = diskCoeff :=
  spectralCoeff_identification_of_prefixed (fun p => (congrFun spectralCoeff_fixed p).le)

theorem diskCoeff_spectral_formula (p : ℕ) : (diskCoeff p).toReal = criticalMoment p := by
  rw [← spectralCoeff_eq_diskCoeff, spectralCoeff_toReal]

theorem diskCoeff_asymptotic :
    Tendsto (fun n : ℕ => ((n : ℝ) ^ 2 / Real.log n) * (diskCoeff n).toReal)
      atTop (𝓝 (8 / Real.pi ^ 2)) := by
  simpa only [diskCoeff_spectral_formula] using criticalMoment_asymptotic

end CriticalFK.F10
