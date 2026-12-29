import CriticalFK.P1302Lattice
import CriticalFK.P1302Numer
import CriticalFK.P562RecipeSupport

/-! P1302: one quotient of the reference sampler from below; the first stage of a block. -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P1302
open I01

/-- Weight ≤ (bound of the normalizer) * (normalized mass). -/
theorem weight_le_normalized {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A]
    (w : A → ℝ≥0∞) (a cemetery : A) {T : ℝ≥0∞} (hT : S13.atomicLaw w univ ≤ T) (hT' : T ≠ ∞) :
    w a ≤ T * S13.normalizeOr cemetery (S13.atomicLaw w) {a} := by
  have he : S13.atomicLaw w {a} = w a := Measure.sum_smul_dirac_singleton
  by_cases h0 : w a = 0
  · rw [h0]; exact zero_le
  have ht : S13.atomicLaw w univ ≠ 0 := by
    intro h
    exact h0 (le_antisymm ((he ▸ measure_mono (subset_univ _)).trans h.le) zero_le)
  have hf : S13.atomicLaw w univ ≠ ∞ := ne_top_of_le_ne_top hT' hT
  rw [S13.normalizeOr, ite_eq_right (not_or.mpr ⟨ht, hf⟩), Measure.smul_apply, smul_eq_mul, he,
    ← mul_assoc]
  calc w a = S13.atomicLaw w univ * (S13.atomicLaw w univ)⁻¹ * w a := by
        rw [ENNReal.mul_inv_cancel ht hf, one_mul]
    _ ≤ _ := by gcongr

theorem one_le_peelingTime {P : ℝ} (hP : 1 < P) : 1 ≤ F05.peelingTime P := by
  unfold F05.peelingTime
  have h1 := Real.log_pos hP
  have h2 := Real.log_le_sub_one_of_pos (by linarith : 0 < P)
  have h3 := Real.pi_gt_three
  have h4 : 1 ≤ P / Real.log P := by rw [le_div_iff₀ h1]; linarith
  have h5 : 1 ≤ Real.pi ^ 2 / 2 := by nlinarith
  first
  | (calc (1:ℝ) = 1 * 1 := by ring
      _ ≤ (Real.pi ^ 2 / 2) * (P / Real.log P) := by gcongr
      _ = _ := by ring)

/-- Normalizer of the words and runs of one block. -/
theorem raw_total (hE : S08.E5_1) (s t : ℕ) {P : ℝ} (hP : 1 < P) :
    S13.atomicLaw (S13.rawReferenceMass stepDecorationMass P (sweeps := s) (chunks := t)) univ ≤
      ENNReal.ofReal (10 * F05.peelingTime P) ^ s * ENNReal.ofReal (10 * P) ^ t := by
  rw [P309.atomicLaw_univ]
  let fw (a : Σ lengths : Fin s → ℕ,
      ∀ i, Fin (lengths i) → S08.RawMove × StepDecoration) : ℝ≥0∞ :=
    ∏ i, S13.positiveCountMass (F05.peelingTime P) (a.1 i) *
      ∏ k, ENNReal.ofReal (S08.moveWeight S03.cStar S03.f S03.gTilde (a.2 i k).1) *
        stepDecorationMass (a.2 i k).1 (a.2 i k).2
  let cw (a : Σ _ : Fin t → ℕ, Fin t → List ℕ) : ℝ≥0∞ :=
    ∏ j, S13.positiveCountMass P (a.1 j) * S13.chunkMass (a.1 j) (a.2 j)
  change (∑' a : S13.RawReferenceStage StepDecoration s t, fw a.1 * cw a.2) ≤ _
  rw [ENNReal.tsum_prod']
  change (∑' a, ∑' b, fw a * cw b) ≤ _
  simp only [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
  change (∑' a, fw a) * (∑' a, cw a) ≤ _
  rw [show (∑' a, fw a) = _ from P562.decorated_words_sum hE s P,
    show (∑' a, cw a) = _ from P562.chunks_sum t P, Finset.prod_const, Finset.prod_const,
    Finset.card_univ, Finset.card_univ, Fintype.card_fin, Fintype.card_fin]
  exact mul_le_mul' (pow_le_pow_left' (count_sum_le (one_le_peelingTime hP)) s)
    (pow_le_pow_left' (count_sum_le hP.le) t)

/-- A length between 1 and K units has a weight bounded below. -/
theorem count_floor {S K : ℝ} (hS : 0 < S) (hK : 1 ≤ K) {n : ℕ} (hn : n ≠ 0) (h : (n : ℝ) ≤ K * S) :
    ENNReal.ofReal (floorFactor K) ≤ S13.positiveCountMass S n := by
  rw [S13.positiveCountMass, ite_eq_right hn]
  refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
  have r1 : 0 ≤ (n : ℝ) / S := by positivity
  have r2 : (n : ℝ) / S ≤ K := (div_le_iff₀ hS).mpr h
  nlinarith

/-- Integers up to K units have a Gaussian weight bounded below. -/
theorem gauss_floor {d : ℕ} {P K : ℝ} (hP : 0 < P) (o : Fin d → ℤ)
    (h : ∀ i, |(o i : ℝ)| ≤ K * P) :
    ENNReal.ofReal (floorFactor K) ^ d ≤ S13.gaussianWeight P 1 0 o := by
  unfold S13.gaussianWeight
  rw [← ENNReal.ofReal_pow (floorFactor_pos K).le, floorFactor, ← Real.exp_nat_mul]
  refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
  have : ∑ i, ((o i : ℝ) / P - (0 : Fin d → ℝ) i) ^ 2 ≤ ∑ _i : Fin d, (K+1) ^ 2 := by
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Pi.zero_apply, sub_zero, ← sq_abs, abs_div, abs_of_pos hP]
    have : |(o i : ℝ)| / P ≤ K + 1 := by
      rw [div_le_iff₀ hP]; nlinarith [h i]
    gcongr
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
  linarith

/-- In the tube the first stage weight is at least a constant times the words. -/
theorem raw_floor {s t : ℕ} {P K : ℝ} (hP : 1 < P) (hK : 1 ≤ K) (a : ReferenceRaw s t)
    (h1 : ∀ i, a.1.1 i ≠ 0 ∧ (a.1.1 i : ℝ) ≤ K * F05.peelingTime P)
    (h2 : ∀ j, a.2.1 j ≠ 0 ∧ (a.2.1 j : ℝ) ≤ K * P) :
    ENNReal.ofReal (floorFactor K) ^ (s + t) *
      ((∏ i, ∏ k, ENNReal.ofReal (S08.moveWeight S03.cStar S03.f S03.gTilde (a.1.2 i k).1) *
        stepDecorationMass (a.1.2 i k).1 (a.1.2 i k).2) *
      ∏ j, S13.chunkMass (a.2.1 j) (a.2.2 j)) ≤ S13.rawReferenceMass stepDecorationMass P a := by
  have e1 : ENNReal.ofReal (floorFactor K) ^ s ≤
      ∏ i, S13.positiveCountMass (F05.peelingTime P) (a.1.1 i) := by
    have := Finset.prod_le_prod (s := (Finset.univ : Finset (Fin s)))
      fun i _ => count_floor (peelingTime_pos hP) hK (h1 i).1 (h1 i).2
    simpa using this
  have e2 : ENNReal.ofReal (floorFactor K) ^ t ≤ ∏ j, S13.positiveCountMass P (a.2.1 j) := by
    have := Finset.prod_le_prod (s := (Finset.univ : Finset (Fin t)))
      fun i _ => count_floor (by linarith : (0:ℝ) < P) hK (h2 i).1 (h2 i).2
    simpa using this
  unfold S13.rawReferenceMass
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
  calc _ = (ENNReal.ofReal (floorFactor K) ^ s * _) * (ENNReal.ofReal (floorFactor K) ^ t * _) := by
        rw [pow_add]; exact mul_mul_mul_comm _ _ _ _
    _ ≤ _ := mul_le_mul' (mul_le_mul' e1 le_rfl) (mul_le_mul' e2 le_rfl)

end CriticalFK.P1302
