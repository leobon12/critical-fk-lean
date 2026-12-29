import CriticalFK.P421Maximal
import CriticalFK.P421Moment

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal BigOperators Classical
namespace CriticalFK.P421

def scaleConstant : ℝ := 2 / Real.pi^2
def scale (T : ℝ) : ℝ := scaleConstant * T * Real.log T

lemma scaleConstant_pos : 0 < scaleConstant := by unfold scaleConstant; positivity

lemma scaleConstant_le_one : scaleConstant ≤ 1 := by
  unfold scaleConstant
  rw [div_le_one (by positivity)]
  nlinarith [Real.two_le_pi]

lemma scale_pos {T : ℝ} (hT : 1 < T) : 0 < scale T :=
  mul_pos (mul_pos scaleConstant_pos (by linarith)) (Real.log_pos hT)

lemma scale_ge_self {T : ℝ} (hT : 0 ≤ T) (hlog : 1/scaleConstant ≤ Real.log T) :
    T ≤ scale T := by
  have h := (div_le_iff₀ scaleConstant_pos).mp hlog
  dsimp [scale]
  nlinarith [mul_le_mul_of_nonneg_left h hT]

lemma scale_le_square {T : ℝ} (hT : 1 ≤ T) : scale T ≤ T^2 := by
  have ht : 0 < T := by linarith
  have hl := Real.log_nonneg hT
  have hu : Real.log T ≤ T := (Real.log_le_sub_one_of_pos ht).trans (by linarith)
  calc
    scale T ≤ 1 * T * T := by
      dsimp [scale]
      gcongr
      exact scaleConstant_le_one
    _ = _ := by ring

lemma log_scale_le {T : ℝ} (hT : 1 < T) : Real.log (scale T) ≤ 2 * Real.log T := by
  calc _ ≤ Real.log (T^2) := Real.log_le_log (scale_pos hT) (scale_le_square hT.le)
    _ = _ := by rw [Real.log_pow]; norm_num

lemma scaled_length_log_bound {T c : ℝ} {n : ℕ} (hT : 1 < T)
    (hc : 0 ≤ c) (hn : (n:ℝ) ≤ c*T) :
    n * Real.log (scale T) / scale T ≤ 2*c/scaleConstant := by
  have hp := scale_pos hT
  have ht : 0 < T := by linarith
  have hl := Real.log_pos hT
  calc
    _ ≤ (n:ℝ) * (2 * Real.log T) / scale T := by
      gcongr
      exact log_scale_le hT
    _ ≤ (c*T) * (2 * Real.log T) / scale T := by gcongr
    _ = _ := by unfold scale; field_simp <;> ring

/-- Uniform ordinary fractional moments at the logarithmic scale, for every
word of at most a fixed multiple of the macroscopic time. -/
theorem wordMaximum_moment {w : ℤ → ℝ} (h : P33.LogTail w)
    {θ c : ℝ} (hθ : 0 < θ) (hθ1 : θ < 1) (hc : 0 < c) :
    ∃ K : ℝ, 0 < K ∧ ∃ T₀ : ℝ, 2 ≤ T₀ ∧
    ∀ T : ℝ, T₀ ≤ T → ∀ n : ℕ, (n:ℝ) ≤ c*T →
      (∫⁻ v, ENNReal.ofReal (1 + (wordMaximum v / scale T)^θ)
        ∂P33.wordLaw w n) ≤ ENNReal.ofReal K := by
  have hk := scaleConstant_pos
  obtain ⟨B, hB, C, hC, ht⟩ := wordMaximum_dyadic_tail h
  obtain ⟨G, hG, hg⟩ := moment_of_logarithmic_tail hθ hθ1
  let L := max 1 (max (1/scaleConstant) (2*c*C/scaleConstant))
  let T₀ := max 2 (max B (Real.exp L))
  refine ⟨G * (1 + 720 * (2*c/scaleConstant)), by positivity, T₀, le_max_left _ _,
    fun T hT n hn => ?_⟩
  have hT2 : 2 ≤ T := (le_max_left _ _).trans hT
  have hT1 : 1 < T := by linarith
  have hT0 : 0 < T := by linarith
  have hB0 : B ≤ T := (le_max_left B _).trans ((le_max_right _ _).trans hT)
  have hL : L ≤ Real.log T := (Real.le_log_iff_exp_le hT0).mpr
    ((le_max_right B _).trans ((le_max_right _ _).trans hT))
  have hP : T ≤ scale T := scale_ge_self hT0.le
    (((le_max_left _ _).trans (le_max_right _ _)).trans hL)
  have hLC : 2*c*C/scaleConstant ≤ Real.log T :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans hL
  have hLC' := (div_le_iff₀ scaleConstant_pos).mp hLC
  have hmean : (n:ℝ)*C ≤ scale T/2 := by
    have hnc := mul_le_mul_of_nonneg_right hn hC.le
    have hbig := mul_le_mul_of_nonneg_right hLC' hT0.le
    dsimp [scale]
    nlinarith
  letI := h.isProbabilityMeasure_move
  haveI : IsProbabilityMeasure (P33.wordLaw w n) := by unfold P33.wordLaw; infer_instance
  apply hg _ (P33.wordLaw w n) (fun v => wordMaximum v / scale T)
    (measurable_of_countable _) (fun v => div_nonneg (wordMaximum_nonneg v) (scale_pos hT1).le)
    _ (by positivity)
  intro k
  have he : {v : Fin n → S08.RawMove | (2:ℝ)^k < wordMaximum v / scale T} =
      {v | (2:ℝ)^k * scale T < wordMaximum v} := by
    ext v
    exact lt_div_iff₀ (scale_pos hT1)
  rw [he]
  refine (ht (scale T) (hB0.trans hP) n hmean k).trans
    (ENNReal.ofReal_le_ofReal ?_)
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (scaled_length_log_bound hT1 hc.le hn) (by norm_num))
      (by positivity)) (by positivity)

end CriticalFK.P421
