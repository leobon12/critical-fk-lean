import CriticalFK.P421Oscillation
import CriticalFK.S22StatementsShell

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal BigOperators Classical
namespace CriticalFK.P421

lemma scale_next_bounds {T R : ℝ} (hR : 1 < R) (hT : R^2 ≤ T) :
    0 < scale (T/R) ∧ scale (T/R)*R ≤ scale T := by
  have hr0 : 0 < R := by linarith
  have ht0 : 0 < T := (sq_pos_of_pos hr0).trans_le hT
  have ht1 : 1 < T/R := by rw [lt_div_iff₀ hr0]; nlinarith
  refine ⟨scale_pos ht1, ?_⟩
  have hdiv : T/R ≤ T := div_le_self ht0.le hR.le
  have hlog := Real.log_le_log (div_pos ht0 hr0) hdiv
  have hk := scaleConstant_pos
  calc
    scale (T/R)*R = scaleConstant*T*Real.log (T/R) := by
      unfold scale
      field_simp
    _ ≤ scaleConstant*T*Real.log T := mul_le_mul_of_nonneg_left hlog (by positivity)
    _ = _ := rfl

lemma singular_weight_transfer {θ a D P Q R : ℝ}
    (hθ : 0 ≤ θ) (ha : 0 < a) (hP : 0 < P) (hQ : 0 < Q) (hR : 0 < R)
    (hQP : Q*R ≤ P) (hD : a*P ≤ D) :
    S22.momentWeight θ D P ≤
      ENNReal.ofReal ((1+1/a^θ)*R^(-θ)) * S22.momentWeight θ D Q := by
  have hd : 0 < D := (mul_pos ha hP).trans_le hD
  have hxa : a ≤ D/P := (le_div_iff₀ hP).mpr hD
  have hap : 0 < a^θ := Real.rpow_pos_of_pos ha _
  have hx : a^θ ≤ (D/P)^θ := Real.rpow_le_rpow ha.le hxa hθ
  have h1 : 1 ≤ (D/P)^θ / a^θ := (le_div_iff₀ hap).mpr (by simpa using hx)
  have hsum : 1+(D/P)^θ ≤ (1+1/a^θ)*(D/P)^θ := by
    rw [div_eq_mul_inv] at h1
    simp only [one_div]
    nlinarith
  have hr : D/P ≤ (D/Q)/R := by
    calc
      _ ≤ D/(Q*R) := div_le_div_of_nonneg_left hd.le (mul_pos hQ hR) hQP
      _ = _ := by ring
  have hrp := Real.rpow_le_rpow (div_pos hd hP).le hr hθ
  rw [Real.div_rpow (div_pos hd hQ).le hR.le] at hrp
  have hrp' : (D/P)^θ ≤ (D/Q)^θ*R^(-θ) := by
    simpa only [Real.rpow_neg hR.le, div_eq_mul_inv] using hrp
  have hC : 0 ≤ 1+1/a^θ := by positivity
  have hRp : 0 ≤ R^(-θ) := by positivity
  rw [S22.momentWeight, S22.momentWeight, ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ (1+1/a^θ)*(D/P)^θ := hsum
    _ ≤ (1+1/a^θ)*((D/Q)^θ*R^(-θ)) := mul_le_mul_of_nonneg_left hrp' hC
    _ ≤ _ := by nlinarith

/-- The singularity alternative requires only the ordinary moment estimate. -/
theorem SingularShellBound_of : S22.SingularShellBound := by
  intro θ c₁ c₂ a hθ hθ1 hc₁ hc ha
  obtain ⟨K, hK, T₁, hT₁, H⟩ := shell_ordinary_moment hθ hθ1 (hc₁.trans_le hc)
  refine ⟨K*(1+1/a^θ), by positivity, fun R hR =>
    ⟨max ((R:ℝ)^2) T₁, le_max_left _ _, fun T D n hT hn hD => ?_⟩⟩
  have hr : (1:ℝ) < R := by exact_mod_cast (show 1 < R by omega)
  have ht : (R:ℝ)^2 ≤ T := (le_max_left _ _).trans hT
  have ht₁ : T₁ ≤ T := (le_max_right _ _).trans hT
  have htp : 0 < scale T := scale_pos (by linarith)
  have hd0 : 0 ≤ D := ((mul_pos ha htp).trans_le hD).le
  obtain ⟨hq, hqp⟩ := scale_next_bounds hr ht
  change S22.shellIntegral n (fun w => S22.momentWeight θ
    (D+S22.shellOscillation n w) (scale T)) ≤
    ENNReal.ofReal ((K*(1+1/a^θ))*(R:ℝ)^(-θ))*S22.momentWeight θ D (scale (T/R))
  calc
    _ ≤ ENNReal.ofReal K * S22.momentWeight θ D (scale T) :=
      H T D ht₁ hd0 n (fun d => (hn d).2)
    _ ≤ ENNReal.ofReal K *
        (ENNReal.ofReal ((1+1/a^θ)*(R:ℝ)^(-θ))*S22.momentWeight θ D (scale (T/R))) := by
      gcongr
      exact singular_weight_transfer hθ.le ha htp hq (by linarith) hqp hD
    _ = _ := by rw [← mul_assoc, ← ENNReal.ofReal_mul hK.le]; congr 2 <;> ring

#print axioms SingularShellBound_of

end CriticalFK.P421
