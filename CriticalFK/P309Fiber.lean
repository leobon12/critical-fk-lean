import CriticalFK.S13StatementsReference
import CriticalFK.P309Gaussian

/-! Normalization on the supplied exact fiber, with no enlargement of its support. -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators
namespace CriticalFK.P309

lemma atomicLaw_univ {A : Type*} [MeasurableSpace A] (w : A → ℝ≥0∞) :
    S13.atomicLaw w univ = ∑' a, w a := by
  rw [S13.atomicLaw, Measure.sum_apply _ MeasurableSet.univ]
  simp

lemma fiberMass_total_pos {d : ℕ} (F : Set (Fin d → ℤ)) (hF : F.Nonempty)
    (P σ : ℝ) (m : Fin d → ℝ) : 0 < S13.atomicLaw (S13.fiberMass F P σ m) univ := by
  obtain ⟨x, hx⟩ := hF
  rw [atomicLaw_univ]
  have hpos : 0 < S13.fiberMass F P σ m x := by
    simp [S13.fiberMass, hx, S13.gaussianWeight, Real.exp_pos]
  exact hpos.trans_le (ENNReal.le_tsum x)

lemma fiberMass_total_lt_top {d : ℕ} (F : Set (Fin d → ℤ))
    (P σ : ℝ) (hP : 0 < P) (hσ : 0 < σ) (m : Fin d → ℝ) :
    S13.atomicLaw (S13.fiberMass F P σ m) univ < ⊤ := by
  rw [atomicLaw_univ]
  refine lt_of_le_of_lt (ENNReal.tsum_le_tsum fun x => ?_)
    (lt_top_iff_ne_top.mpr (gaussianWeight_sum_ne_top P σ hP hσ m))
  classical
  simp only [S13.fiberMass]
  split_ifs <;> simp

lemma fiberMass_supported {d : ℕ} (F : Set (Fin d → ℤ))
    (P σ : ℝ) (m : Fin d → ℝ) :
    S13.atomicLaw (S13.fiberMass F P σ m) F =
      S13.atomicLaw (S13.fiberMass F P σ m) univ := by
  classical
  rw [atomicLaw_univ, S13.atomicLaw, Measure.sum_apply _ F.to_countable.measurableSet]
  refine tsum_congr fun x => ?_
  by_cases hx : x ∈ F <;>
    simp [Measure.smul_apply, Measure.dirac_apply' _ F.to_countable.measurableSet,
      S13.fiberMass, hx]

theorem D7_14_fiber_of : CriticalFK.S13.D7_14_fiber := by
  intro d F hF P σ hP hσ m
  have hpos := fiberMass_total_pos F hF P σ m
  have hfin := fiberMass_total_lt_top F P σ hP hσ m
  have hn : ¬(S13.atomicLaw (S13.fiberMass F P σ m) univ = 0 ∨
      S13.atomicLaw (S13.fiberMass F P σ m) univ = ⊤) :=
    not_or.mpr ⟨ne_of_gt hpos, ne_of_lt hfin⟩
  have hnorm : S13.fiberLaw F P σ m =
      (S13.atomicLaw (S13.fiberMass F P σ m) univ)⁻¹ •
        S13.atomicLaw (S13.fiberMass F P σ m) := by
    simp only [S13.fiberLaw, S13.normalizeOr, hn, ↓reduceIte]
  refine ⟨hpos, hfin, ?_, ?_⟩
  · rw [hnorm]
    constructor
    simp only [Measure.smul_apply, smul_eq_mul]
    exact ENNReal.inv_mul_cancel (ne_of_gt hpos) (ne_of_lt hfin)
  · rw [hnorm, Measure.smul_apply, smul_eq_mul, fiberMass_supported]
    exact ENNReal.inv_mul_cancel (ne_of_gt hpos) (ne_of_lt hfin)

end CriticalFK.P309
