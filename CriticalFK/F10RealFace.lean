import CriticalFK.F10SpectralCoefficient
import CriticalFK.F10FaceCoefficients

/-! Absolute summability and diagonal grouping of the real face coefficients. -/
noncomputable section
open scoped NNReal ENNReal BigOperators
namespace CriticalFK.F10

def spectralFaceTerm (p : ℕ) (a : ℕ × ℕ) : ℝ :=
  (nbKernel a.1 a.2 : ℝ) * criticalMoment a.2 * criticalMoment (p + a.1)

def spectralFace (p : ℕ) : ℝ := ∑' a, spectralFaceTerm p a

theorem spectralFace_ennreal_sum :
    (∑' p, ∑' k, ∑' l, (nbKernel k l : ℝ≥0∞) * spectralCoeff l * spectralCoeff (p + k)) = 2 := by
  rw [tsum_disk_face, spectralCoeff_sum]
  have h := congrArg (fun x : ℝ≥0 => (x : ℝ≥0∞))
    (show (1 / 2 : ℝ≥0) * (2 * 2) = 2 by norm_num)
  simpa only [ENNReal.coe_mul, ENNReal.coe_div', ENNReal.coe_one, ENNReal.coe_ofNat] using h

theorem spectralFace_ennreal_ne_top (p : ℕ) :
    (∑' a : ℕ × ℕ, (nbKernel a.1 a.2 : ℝ≥0∞) * spectralCoeff a.2 *
      spectralCoeff (p + a.1)) ≠ ⊤ := by
  rw [ENNReal.tsum_prod']
  exact ENNReal.ne_top_of_tsum_ne_top (by rw [spectralFace_ennreal_sum]; norm_num) p

theorem spectralFaceTerm_summable (p : ℕ) : Summable (spectralFaceTerm p) := by
  change Summable (fun a : ℕ × ℕ =>
    (nbKernel a.1 a.2 : ℝ) * criticalMoment a.2 * criticalMoment (p + a.1))
  have h := ENNReal.summable_toReal (spectralFace_ennreal_ne_top p)
  simpa only [spectralFaceTerm, ENNReal.toReal_mul, ENNReal.coe_toReal,
    spectralCoeff_toReal] using h

theorem spectralFace_toReal (p : ℕ) :
    (∑' a : ℕ × ℕ, (nbKernel a.1 a.2 : ℝ≥0∞) * spectralCoeff a.2 *
      spectralCoeff (p + a.1)).toReal = spectralFace p := by
  rw [ENNReal.tsum_toReal_eq]
  · simp only [spectralFace, spectralFaceTerm, ENNReal.toReal_mul, ENNReal.coe_toReal,
      spectralCoeff_toReal]
  · exact fun a => ENNReal.ne_top_of_tsum_ne_top (spectralFace_ennreal_ne_top p) a

theorem spectralFace_summable : Summable spectralFace := by
  have h := ENNReal.summable_toReal (show
      (∑' p, ∑' k, ∑' l, (nbKernel k l : ℝ≥0∞) * spectralCoeff l * spectralCoeff (p + k)) ≠ ⊤ by
    rw [spectralFace_ennreal_sum]; norm_num)
  simpa only [← ENNReal.tsum_prod, spectralFace_toReal] using h

theorem hasSum_triangle_real (f : ℕ × ℕ → ℝ) (hf : Summable f) :
    HasSum (fun n => ∑ k ∈ Finset.range (n + 1), f (k, n - k)) (∑' a, f a) := by
  have h := (triangularEquiv.hasSum_iff.mpr hf.hasSum).sigma
    (fun n => hasSum_fintype (fun k : Fin (n + 1) => f (k.val, n - k.val)))
  convert! h using 1
  funext n
  exact (Fin.sum_univ_eq_sum_range (fun k => f (k, n - k)) (n + 1)).symm

theorem spectralFace_diagonal_hasSum (p : ℕ) :
    HasSum (fun n => ∑ k ∈ Finset.range (n + 1),
      ((n.choose k : ℝ) * (1 / 2) ^ (n + 1)) *
        (criticalMoment (p + k) * criticalMoment (n - k))) (spectralFace p) := by
  have h := hasSum_triangle_real (spectralFaceTerm p) (spectralFaceTerm_summable p)
  convert! h using 1
  funext n
  apply Finset.sum_congr rfl
  intro k hk
  have hk' : k ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  simp only [spectralFaceTerm, nbKernel, NNReal.coe_mul, NNReal.coe_natCast,
    NNReal.coe_pow, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat,
    Nat.add_sub_of_le hk', Nat.choose_symm hk']
  ring

theorem spectralFace_difference (p : ℕ) :
    spectralFace p - spectralFace (p + 1) =
      doubleDiskAverage (fun u v => u * criticalBase u ^ p / (u + v)) := by
  have h := (spectralFace_diagonal_hasSum p).sub (spectralFace_diagonal_hasSum (p + 1))
  have he : HasSum (fun n => doubleDiskAverage (faceSeriesKernel p n))
      (spectralFace p - spectralFace (p + 1)) := by
    convert! h using 1
    funext n
    rw [faceSeriesKernel_doubleAverage, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k _
    rw [show p + 1 + k = p + k + 1 by omega]
    ring
  exact he.unique (faceSeriesKernel_doubleAverage_hasSum p)

end CriticalFK.F10
