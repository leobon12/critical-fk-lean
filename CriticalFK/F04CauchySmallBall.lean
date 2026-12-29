import CriticalFK.F04CauchyDensity
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # Small interval estimates for the Cauchy transition law.

These estimates will be integrated in time in the point-polarity proof.
The normalization is the one of the paper throughout.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace CriticalFK.F04.SmallBall

lemma scale_ne_zero {t : ℝ≥0} (ht : 0 < t) : cauchyTimeScale t ≠ 0 := by
  unfold cauchyTimeScale
  apply mul_ne_zero _ ht.ne'
  intro h
  have he := congrArg (fun x : ℝ≥0 => (x : ℝ)) h
  change Real.pi / 2 = 0 at he
  linarith [Real.pi_pos]

lemma interval_lower {t : ℝ≥0} (ht : 0 < t) {a b c : ℝ}
    (hc : 0 ≤ c) (hab : a ≤ b)
    (h : ∀ u ∈ Ioo a b, c ≤ cauchyPDFReal 0 (cauchyTimeScale t) u) :
    ENNReal.ofReal ((b - a) * c) ≤ (cauchyMeasure 0 (cauchyTimeScale t)) (Ioo a b) := by
  rw [cauchyMeasure_of_scale_ne_zero 0 (scale_ne_zero ht),
    withDensity_apply _ measurableSet_Ioo]
  calc
    ENNReal.ofReal ((b - a) * c) = ∫⁻ _ in Ioo a b, ENNReal.ofReal c := by
      rw [setLIntegral_const, Real.volume_Ioo, ENNReal.ofReal_mul (sub_nonneg.mpr hab)]
      exact mul_comm _ _
    _ ≤ ∫⁻ u in Ioo a b, cauchyPDF 0 (cauchyTimeScale t) u :=
      setLIntegral_mono' measurableSet_Ioo fun u hu => ENNReal.ofReal_le_ofReal (h u hu)

lemma interval_upper {t : ℝ≥0} (ht : 0 < t) {a b c : ℝ}
    (hc : 0 ≤ c) (hab : a ≤ b)
    (h : ∀ u ∈ Ioo a b, cauchyPDFReal 0 (cauchyTimeScale t) u ≤ c) :
    (cauchyMeasure 0 (cauchyTimeScale t)) (Ioo a b) ≤ ENNReal.ofReal ((b - a) * c) := by
  rw [cauchyMeasure_of_scale_ne_zero 0 (scale_ne_zero ht),
    withDensity_apply _ measurableSet_Ioo]
  calc
    (∫⁻ u in Ioo a b, cauchyPDF 0 (cauchyTimeScale t) u) ≤
        ∫⁻ _ in Ioo a b, ENNReal.ofReal c :=
      setLIntegral_mono' measurableSet_Ioo fun u hu => ENNReal.ofReal_le_ofReal (h u hu)
    _ = ENNReal.ofReal ((b - a) * c) := by
      rw [setLIntegral_const, Real.volume_Ioo, ENNReal.ofReal_mul (sub_nonneg.mpr hab)]
      exact mul_comm _ _

lemma density_lower {t : ℝ≥0} (ht : 0 < t) {u : ℝ} (hu : |u| ≤ (t : ℝ)) :
    1 / (2 * (1 + (Real.pi / 2) ^ 2) * (t : ℝ)) ≤
      cauchyPDFReal 0 (cauchyTimeScale t) u := by
  rw [cauchy_density]
  have ht' : 0 < (t : ℝ) := ht
  have hu' : u ^ 2 ≤ (t : ℝ) ^ 2 := by
    rcases le_total u 0 with hu0 | hu0
    · rw [abs_of_nonpos hu0] at hu
      have hh := mul_nonneg (show 0 ≤ (t : ℝ) + u by linarith)
        (show 0 ≤ (t : ℝ) - u by linarith)
      nlinarith
    · rw [abs_of_nonneg hu0] at hu
      have hh := mul_nonneg (sub_nonneg.mpr hu) (add_nonneg t.property hu0)
      nlinarith
  have hd : 0 < 2 * (u ^ 2 + (Real.pi / 2 * (t : ℝ)) ^ 2) := by positivity
  apply (div_le_div_iff₀ (by positivity) hd).mpr
  nlinarith [sq_nonneg (Real.pi / 2)]

lemma centered_lower {t : ℝ≥0} (ht : 0 < t) {r : ℝ}
    (hr : 0 < r) (hrt : r ≤ (t : ℝ)) :
    ENNReal.ofReal (r / ((1 + (Real.pi / 2) ^ 2) * (t : ℝ))) ≤
      (cauchyMeasure 0 (cauchyTimeScale t)) (Ioo (-r) r) := by
  have h := interval_lower ht (a := -r) (b := r)
    (c := 1 / (2 * (1 + (Real.pi / 2) ^ 2) * (t : ℝ)))
    (by positivity) (by linarith) (fun u hu =>
      density_lower ht ((abs_le.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩)))
  convert h using 1
  congr 1
  field_simp
  <;> ring

lemma density_upper {t : ℝ≥0} (ht : 0 < t) {a u : ℝ}
    (ha : a ≠ 0) (hu : |a| / 2 ≤ |u|) :
    cauchyPDFReal 0 (cauchyTimeScale t) u ≤ 2 * (t : ℝ) / a ^ 2 := by
  rw [cauchy_density]
  have ht' : 0 < (t : ℝ) := ht
  have hu' : a ^ 2 ≤ 4 * u ^ 2 := by nlinarith [sq_abs a, sq_abs u, abs_nonneg a]
  apply (div_le_div_iff₀ (by positivity) (sq_pos_of_ne_zero ha)).mpr
  nlinarith [sq_nonneg (Real.pi / 2 * (t : ℝ)), mul_nonneg ht'.le
    (show 0 ≤ 4 * u ^ 2 - a ^ 2 by linarith)]

lemma away_upper {t : ℝ≥0} (ht : 0 < t) {a r : ℝ}
    (ha : a ≠ 0) (hr : 0 ≤ r) (hra : r ≤ |a| / 2) :
    (cauchyMeasure 0 (cauchyTimeScale t)) (Ioo (a - r) (a + r)) ≤
      ENNReal.ofReal (4 * r * (t : ℝ) / a ^ 2) := by
  have h := interval_upper ht (a := a - r) (b := a + r)
    (c := 2 * (t : ℝ) / a ^ 2) (by positivity) (by linarith) (fun u hu => by
      apply density_upper ht ha
      have hu' : |a - u| ≤ r := abs_le.mpr ⟨by linarith [hu.2], by linarith [hu.1]⟩
      have hh : |a| ≤ |a - u| + |u| := by simpa using abs_add_le (a - u) u
      linarith)
  convert h using 1
  congr 1
  ring

lemma away_upper_alltime (t : ℝ≥0) {a r : ℝ}
    (ha : a ≠ 0) (hr : 0 ≤ r) (hra : r ≤ |a| / 2) :
    (cauchyMeasure 0 (cauchyTimeScale t)) (Ioo (a - r) (a + r)) ≤
      ENNReal.ofReal (4 * r * (t : ℝ) / a ^ 2) := by
  rcases eq_or_lt_of_le (show 0 ≤ t from zero_le) with h | h
  · subst t
    have h0 : (0 : ℝ) ∉ Ioo (a - r) (a + r) := by
      intro hh
      have hlt : |a| < r := abs_lt.mpr ⟨by linarith [hh.2], by linarith [hh.1]⟩
      have hp := abs_pos.mpr ha
      linarith
    have hz : cauchyTimeScale 0 = 0 := by
      apply NNReal.coe_injective
      change Real.pi / 2 * 0 = 0
      ring
    rw [hz, cauchyMeasure_zero_scale, Measure.dirac_apply' _ measurableSet_Ioo]
    simp [h0]
  · exact away_upper h ha hr hra

#print axioms centered_lower
#print axioms away_upper

end CriticalFK.F04.SmallBall
