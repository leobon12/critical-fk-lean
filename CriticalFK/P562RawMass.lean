import CriticalFK.P562Nuisance
import CriticalFK.P1402Bias
import CriticalFK.P529

noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P562
open I01

theorem tsum_fin_dependent_prod {d : ℕ} {A : Fin d → Type*}
    (w : (i : Fin d) → A i → ℝ≥0∞) :
    (∑' x : (i : Fin d) → A i, ∏ i, w i (x i)) = ∏ i, ∑' a, w i a := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← (Fin.consEquiv A).tsum_eq]
    simp only [Fin.prod_univ_succ, Fin.consEquiv_apply, Fin.cons_zero, Fin.cons_succ]
    rw [ENNReal.tsum_prod']
    simp_rw [ENNReal.tsum_mul_left, ih (fun i a => w i.succ a), ENNReal.tsum_mul_right]

theorem decorated_step_sum (h : S08.E5_1) :
    (∑' z : S08.RawMove × StepDecoration,
      ENNReal.ofReal (S08.moveWeight S03.cStar S03.f S03.gTilde z.1) *
        stepDecorationMass z.1 z.2) = 1 := by
  rw [ENNReal.tsum_prod']
  simp_rw [ENNReal.tsum_mul_left]
  calc
    _ = ∑' z, ENNReal.ofReal (S08.moveWeight S03.cStar S03.f S03.gTilde z) := by
      apply tsum_congr
      intro z
      by_cases hz : 0 < S08.moveWeight S03.cStar S03.f S03.gTilde z
      · rw [P529.ReferenceDecorationNormalization_of z hz, mul_one]
      · rw [ENNReal.ofReal_eq_zero.mpr (le_of_not_gt hz), zero_mul]
    _ = 1 := h.2.2.1

theorem decorated_words_sum (h : S08.E5_1) (s : ℕ) (P : ℝ) :
    (∑' a : Σ lengths : Fin s → ℕ,
        ∀ i, Fin (lengths i) → S08.RawMove × StepDecoration,
      ∏ i, S13.positiveCountMass (F05.peelingTime P) (a.1 i) *
        ∏ k, ENNReal.ofReal (S08.moveWeight S03.cStar S03.f S03.gTilde (a.2 i k).1) *
          stepDecorationMass (a.2 i k).1 (a.2 i k).2) =
      ∏ _ : Fin s, ∑' n, S13.positiveCountMass (F05.peelingTime P) n := by
  rw [ENNReal.tsum_sigma']
  calc
    _ = ∑' lengths : Fin s → ℕ,
        ∏ i, S13.positiveCountMass (F05.peelingTime P) (lengths i) := by
      apply tsum_congr
      intro lengths
      rw [tsum_fin_dependent_prod (fun i (w : Fin (lengths i) → S08.RawMove × StepDecoration) =>
        S13.positiveCountMass (F05.peelingTime P) (lengths i) *
          ∏ k, ENNReal.ofReal (S08.moveWeight S03.cStar S03.f S03.gTilde (w k).1) *
            stepDecorationMass (w k).1 (w k).2)]
      apply Finset.prod_congr rfl
      intro i _
      rw [ENNReal.tsum_mul_left,
        P309.tsum_fin_prod (lengths i) (fun _ (z : S08.RawMove × StepDecoration) =>
          ENNReal.ofReal (S08.moveWeight S03.cStar S03.f S03.gTilde z.1) *
            stepDecorationMass z.1 z.2)]
      simp only [decorated_step_sum h, Finset.prod_const_one, mul_one]
    _ = _ := P309.tsum_fin_prod _ _

theorem chunks_sum (t : ℕ) (P : ℝ) :
    (∑' a : Σ _ : Fin t → ℕ, Fin t → List ℕ,
      ∏ j, S13.positiveCountMass P (a.1 j) * S13.chunkMass (a.1 j) (a.2 j)) =
      ∏ _ : Fin t, ∑' n, S13.positiveCountMass P n := by
  rw [ENNReal.tsum_sigma']
  calc
    _ = ∑' lengths : Fin t → ℕ, ∏ i, S13.positiveCountMass P (lengths i) := by
      apply tsum_congr
      intro lengths
      rw [P309.tsum_fin_prod t (fun i w =>
        S13.positiveCountMass P (lengths i) * S13.chunkMass (lengths i) w)]
      apply Finset.prod_congr rfl
      intro i _
      rw [ENNReal.tsum_mul_left, P309.D7_14_raw_of.1, mul_one]
    _ = _ := P309.tsum_fin_prod _ _

/-- The first-stage normalizer is finite even when no chart realizes the atom. -/
theorem rawReferenceMass_total_lt_top (h : S08.E5_1) (s t : ℕ)
    (P : ℝ) (hP : 1 < P) :
    S13.atomicLaw (S13.rawReferenceMass stepDecorationMass P
      (sweeps := s) (chunks := t)) univ < ∞ := by
  rw [P309.atomicLaw_univ]
  let fw (a : Σ lengths : Fin s → ℕ,
      ∀ i, Fin (lengths i) → S08.RawMove × StepDecoration) : ℝ≥0∞ :=
    ∏ i, S13.positiveCountMass (F05.peelingTime P) (a.1 i) *
      ∏ k, ENNReal.ofReal (S08.moveWeight S03.cStar S03.f S03.gTilde (a.2 i k).1) *
        stepDecorationMass (a.2 i k).1 (a.2 i k).2
  let cw (a : Σ _ : Fin t → ℕ, Fin t → List ℕ) : ℝ≥0∞ :=
    ∏ j, S13.positiveCountMass P (a.1 j) * S13.chunkMass (a.1 j) (a.2 j)
  change (∑' a : S13.RawReferenceStage StepDecoration s t, fw a.1 * cw a.2) < ∞
  rw [ENNReal.tsum_prod']
  change (∑' a, ∑' b, fw a * cw b) < ∞
  simp only [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
  change (∑' a, fw a) * (∑' a, cw a) < ∞
  rw [show (∑' a, fw a) = _ from decorated_words_sum h s P,
    show (∑' a, cw a) = _ from chunks_sum t P]
  have hp : 0 < F05.peelingTime P := by
    have := Real.log_pos hP
    have : 0 < P := by linarith
    unfold F05.peelingTime
    positivity
  apply ENNReal.mul_lt_top
  · exact ENNReal.prod_lt_top fun _ _ => (P308.D7_14_counts_of _ hp).2
  · exact ENNReal.prod_lt_top fun _ _ => (P308.D7_14_counts_of _ (by linarith)).2

/-- The same for the mass with the size-biased first run (K32). -/
theorem block_total_lt_top (h : S08.E5_1) {k : ℕ} (l : ReferenceLayout k) (P : ℝ) (hP : 1 < P) :
    S13.atomicLaw (P1402.blockMass l P) univ < ∞ := by
  rw [P1402.block_total]; exact rawReferenceMass_total_lt_top h _ _ P hP

end CriticalFK.P562
