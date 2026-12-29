import CriticalFK.P75CriticalIntegral
import CriticalFK.F03RationalHilbert

noncomputable section
open Real MeasureTheory Filter Set
open scoped Topology
namespace CriticalFK.P75
open F03

/-- The numerator removes the corner singularity of the critical rational kernel. -/
def criticalCubicKernel (x φ : ℝ) : ℝ :=
  cos φ ^ 3 / (cos φ ^ 2 + max x 0 * sin φ ^ 2)

lemma criticalCubicKernel_bound (x φ : ℝ) :
    |criticalCubicKernel x φ| ≤ |cos φ| := by
  have hd : 0 ≤ cos φ ^ 2 + max x 0 * sin φ ^ 2 := by positivity
  by_cases hc : cos φ = 0
  · simp [criticalCubicKernel, hc]
  have hd' : 0 < cos φ ^ 2 + max x 0 * sin φ ^ 2 :=
    add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hc) (by positivity)
  rw [criticalCubicKernel, abs_div, abs_of_pos hd', abs_pow]
  apply (div_le_iff₀ hd').mpr
  calc
    |cos φ| ^ 3 = |cos φ| * cos φ ^ 2 := by rw [← sq_abs]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (abs_nonneg _)

lemma criticalCubicKernel_continuous :
    Continuous (Function.uncurry criticalCubicKernel) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  by_cases hc : cos p.2 = 0
  · have hb : Tendsto (fun q : ℝ × ℝ => |cos q.2|) (𝓝 p) (𝓝 0) := by
      simpa only [Function.comp_def, hc, abs_zero] using
        ((continuous_cos.comp continuous_snd).abs.continuousAt.tendsto :
          Tendsto (fun q : ℝ × ℝ => |cos q.2|) (𝓝 p) (𝓝 |cos p.2|))
    have hz : Function.uncurry criticalCubicKernel p = 0 := by
      simp [Function.uncurry, criticalCubicKernel, hc]
    rw [ContinuousAt, hz]
    apply squeeze_zero_norm (fun q => criticalCubicKernel_bound q.1 q.2) hb
  · apply ContinuousAt.div
    · fun_prop
    · fun_prop
    · exact ne_of_gt (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hc) (by positivity))

def criticalDividedKernel (t x φ : ℝ) : ℝ :=
  ((1 - x) * criticalCubicKernel x φ - t * cos φ) / cutParam 1 t φ

lemma criticalDividedKernel_continuous {t : ℝ} (ht : 0 < t) :
    Continuous (Function.uncurry (criticalDividedKernel t)) := by
  unfold criticalDividedKernel Function.uncurry
  apply Continuous.div
  · exact ((continuous_const.sub continuous_fst).mul
      criticalCubicKernel_continuous).sub ((continuous_cos.comp continuous_snd).const_mul t)
  · exact (cutParam_continuous 1 t).comp continuous_snd
  · intro p
    exact (cutParam_pos zero_lt_one ht p.2).ne'

lemma criticalDividedKernel_average_continuous {t : ℝ} (ht : 0 < t) :
    Continuous (fun x => angleAverage (criticalDividedKernel t x)) := by
  unfold angleAverage
  exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (criticalDividedKernel_continuous ht) 0 (π / 2)).const_mul _

def criticalRationalKernel (x φ : ℝ) : ℝ := cos φ / cutParam 1 x φ

lemma criticalRationalKernel_continuous {x : ℝ} (hx : 0 < x) :
    Continuous (criticalRationalKernel x) :=
  continuous_cos.div (cutParam_continuous _ _) (fun φ => (cutParam_pos zero_lt_one hx φ).ne')

lemma critical_rational_divided {t x : ℝ} (ht : 0 < t) (hx : 0 < x)
    (hne : x ≠ t) (φ : ℝ) :
    (x * (1-x) * criticalRationalKernel x φ -
      t * (1-t) * criticalRationalKernel t φ) / (x-t) =
      criticalDividedKernel t x φ := by
  have hdx := (cutParam_pos zero_lt_one hx φ).ne'
  have hdt := (cutParam_pos zero_lt_one ht φ).ne'
  have he : cos φ ^ 2 + x * sin φ ^ 2 = cutParam 1 x φ := by
    simp [cutParam]
  unfold criticalRationalKernel criticalDividedKernel criticalCubicKernel
  rw [max_eq_left hx.le, he]
  field_simp [hdx, hdt, sub_ne_zero.mpr hne]
  unfold cutParam
  ring

lemma integral_criticalRationalKernel {x : ℝ} (hx : 0 < x) (hx1 : x < 1) :
    (∫ φ in 0..π / 2, criticalRationalKernel x φ) =
      log ((1 + sqrt (1-x)) / sqrt x) / sqrt (1-x) := by
  let s := sqrt (1-x)
  have hs : 0 < s := sqrt_pos.mpr (by linarith)
  have hs2 : s^2 = 1-x := sq_sqrt (by linarith)
  have hs1 : s < 1 := by nlinarith
  let A := fun φ : ℝ => 1 + s * sin φ
  let B := fun φ : ℝ => 1 - s * sin φ
  have hA (φ : ℝ) : 0 < A φ := by
    dsimp [A]
    nlinarith [neg_one_le_sin φ]
  have hB (φ : ℝ) : 0 < B φ := by
    dsimp [B]
    nlinarith [sin_le_one φ]
  let H := fun φ : ℝ => (log (A φ) - log (B φ)) / (2*s)
  have hH : Continuous H := by
    exact (((by fun_prop : Continuous A).log (fun φ => (hA φ).ne')).sub
      ((by fun_prop : Continuous B).log (fun φ => (hB φ).ne'))).div_const _
  have hd (φ : ℝ) : HasDerivAt H (criticalRationalKernel x φ) φ := by
    have ha : HasDerivAt A (s*cos φ) φ := ((hasDerivAt_sin φ).const_mul s).const_add 1
    have hb : HasDerivAt B (-s*cos φ) φ := by
      convert! ((hasDerivAt_sin φ).const_mul s).const_sub 1 using 1 <;> ring
    have hh := ((ha.log (hA φ).ne').sub (hb.log (hB φ).ne')).div_const (2*s)
    convert! hh using 1
    have he : A φ * B φ = cutParam 1 x φ := by
      dsimp [A, B, cutParam]
      nlinarith [sin_sq_add_cos_sq φ]
    unfold criticalRationalKernel
    rw [← he]
    field_simp [(hA φ).ne', (hB φ).ne', hs.ne']
    dsimp [A, B]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun φ _ => hd φ) ((criticalRationalKernel_continuous hx).intervalIntegrable _ _)]
  change H (π/2) - H 0 = log ((1+s)/sqrt x)/s
  have hprod : (1+s)*(1-s) = x := by nlinarith
  have hlog : log x = log (1+s) + log (1-s) := by
    rw [← hprod, log_mul (by positivity) (by linarith)]
  rw [log_div (by positivity) (sqrt_pos.mpr hx).ne', log_sqrt hx.le]
  simp only [H, A, B, sin_pi_div_two, sin_zero, mul_one, mul_zero, add_zero,
    sub_zero, log_one, sub_self, zero_div]
  field_simp
  linarith

lemma critical_inversionDensity_rational {x : ℝ} (hx : 0 < x) (hx1 : x < 1) :
    inversionDensity 0 1 x = cutRoot 0 1 x / (2*π) *
      angleAverage (criticalRationalKernel x) := by
  have hs : 0 < sqrt x := sqrt_pos.mpr hx
  have hs1 : sqrt x < 1 := by nlinarith [sq_sqrt hx.le]
  have h := critical_inversionDensity (b := 1) zero_lt_one hs hs1
  simp only [one_pow, one_mul, sq_sqrt hx.le] at h
  rw [h, angleAverage, integral_criticalRationalKernel hx hx1]
  have hr : cutRoot 0 1 x = sqrt x * sqrt (1-x) := by
    rw [cutRoot, sub_zero, sqrt_mul hx.le]
  rw [hr]
  field_simp [pi_ne_zero, (sqrt_pos.mpr (show 0 < 1-x by linarith)).ne']

lemma critical_rational_divided_zero {t : ℝ} (ht : 0 < t)
    {φ : ℝ} (hφ : φ ∈ Ioo 0 (π/2)) :
    criticalDividedKernel t 0 φ = (1-t)*criticalRationalKernel t φ := by
  have hc : cos φ ≠ 0 := (sin_cos_pos_of_angle hφ).2.ne'
  unfold criticalDividedKernel criticalCubicKernel criticalRationalKernel
  simp only [max_self, zero_mul, add_zero, sub_zero]
  field_simp

end CriticalFK.P75
