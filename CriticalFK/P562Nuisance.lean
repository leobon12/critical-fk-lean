import CriticalFK.P562Probability
import CriticalFK.P309Raw
import CriticalFK.P309Fiber
import CriticalFK.P308Counts
import CriticalFK.S08StatementsPeeling

noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P562
open I01

def wordMass (P : ℝ) (w : List S08.RawMove) : ℝ≥0∞ :=
  S13.positiveCountMass (F05.peelingTime P) w.length *
    (w.map fun z => ENNReal.ofReal (S08.moveWeight S03.cStar S03.f S03.gTilde z)).prod

theorem wordMass_sum (h : S08.E5_1) (P : ℝ) :
    ∑' w, wordMass P w = ∑' n, S13.positiveCountMass (F05.peelingTime P) n := by
  have he : ∀ w, wordMass P w = ∑' n,
      S13.positiveCountMass (F05.peelingTime P) n *
      S13.rawWordMass (fun z => ENNReal.ofReal
        (S08.moveWeight S03.cStar S03.f S03.gTilde z)) n w := by
    intro w
    rw [tsum_eq_single w.length]
    · simp [wordMass, S13.rawWordMass]
    · intro n hn
      simp [S13.rawWordMass, Ne.symm hn]
  simp_rw [he]
  rw [ENNReal.tsum_comm]
  simp_rw [ENNReal.tsum_mul_left, P309.rawWordMass_sum _ h.2.2.1, mul_one]

theorem wordMass_sum_ne_top (h : S08.E5_1) (P : ℝ) (hP : 1 < P) :
    (∑' w, wordMass P w) ≠ ∞ := by
  rw [wordMass_sum h]
  have hp : 0 < F05.peelingTime P := by
    have := Real.log_pos hP
    have : 0 < P := by linarith
    unfold F05.peelingTime
    positivity
  exact (P308.D7_14_counts_of _ hp).2.ne

/-- A single common upper bound works for retained and unretained words. -/
def wordEnvelope (P : ℝ) (w : List S08.RawMove) : ℝ≥0∞ :=
  (if w = [] then 1 else 0) + wordMass P w

theorem wordEnvelope_sum_ne_top (h : S08.E5_1) (P : ℝ) (hP : 1 < P) :
    (∑' w, wordEnvelope P w) ≠ ∞ := by
  simp only [wordEnvelope, ENNReal.tsum_add]
  rw [tsum_ite_eq]
  exact ENNReal.add_ne_top.mpr ⟨(by simp), wordMass_sum_ne_top h P hP⟩

/-- Unit mass at zero dominates the retained-discrepancy convention. -/
def discrepancyEnvelope (P : ℝ) (n : ℤ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-(n : ℝ)^2 / (2*P)))

theorem discrepancyEnvelope_sum_ne_top (P : ℝ) (hP : 0 < P) :
    (∑' n, discrepancyEnvelope P n) ≠ ∞ := by
  have he : ∀ n : ℤ, discrepancyEnvelope P n =
      ENNReal.ofReal (Real.exp (-((n : ℝ) / Real.sqrt P - 0)^2 / (2*1^2))) := by
    intro n
    unfold discrepancyEnvelope
    congr 2
    rw [sub_zero, div_pow, Real.sq_sqrt hP.le]
    ring
  simp_rw [he]
  exact (P309.integer_gaussian_summable (Real.sqrt P) 1 0
    (Real.sqrt_pos.mpr hP) (by norm_num)).tsum_ofReal_ne_top

theorem nuisanceMass_le (c : FiniteChartCode) (P : ℝ) (a : BlockAtoms c)
    (n : NuisanceStage c) :
    nuisanceMass c P a n ≤
      (∏ j, discrepancyEnvelope P (n.1 j)) *
      S13.gaussianWeight P 1 0 n.2.1 * ∏ i, wordEnvelope P (n.2.2 i) := by
  apply mul_le_mul'
  · apply mul_le_mul'
    · apply Finset.prod_le_prod'
      intro j _
      split_ifs with hj hzero
      · simp [discrepancyEnvelope, hzero]
      · exact zero_le
      · rfl
    · simp only [S13.fiberMass]
      split_ifs <;> simp
  · apply Finset.prod_le_prod'
    intro i _
    split_ifs with hi he he
    · exact le_add_right (by simp [wordEnvelope, he])
    · exact zero_le
    · exact le_add_left le_rfl
    · exact zero_le

/-- The completion mass is summable uniformly in the chosen affine fibre.
Endpoint restrictions can only decrease the independent Gaussian/word bound. -/
theorem nuisanceMass_total_lt_top (h : S08.E5_1) (c : FiniteChartCode)
    (P : ℝ) (hP : 1 < P) (a : BlockAtoms c) :
    S13.atomicLaw (nuisanceMass c P a) univ < ∞ := by
  have hP0 : 0 < P := by linarith
  rw [P309.atomicLaw_univ]
  refine lt_of_le_of_lt (ENNReal.tsum_le_tsum (nuisanceMass_le c P a)) ?_
  rw [ENNReal.tsum_prod']
  simp_rw [ENNReal.tsum_prod', mul_assoc, ENNReal.tsum_mul_left,
    ENNReal.tsum_mul_right]
  rw [P309.tsum_fin_prod, P309.tsum_fin_prod]
  apply ENNReal.mul_lt_top
  · apply ENNReal.prod_lt_top
    intro _ _
    exact (discrepancyEnvelope_sum_ne_top P hP0).lt_top
  · apply ENNReal.mul_lt_top
    · exact (P309.gaussianWeight_sum_ne_top P 1 hP0 (by norm_num) 0).lt_top
    · apply ENNReal.prod_lt_top
      intro _ _
      exact (wordEnvelope_sum_ne_top h P hP).lt_top

end CriticalFK.P562
