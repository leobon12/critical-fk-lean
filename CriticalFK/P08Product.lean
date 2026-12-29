import CriticalFK.P08Probability
import LQGMetric.Papers.DFGPS.P3_10Moment

noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace CriticalFK.P08

theorem tail_weaken {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ≥0∞} {C a b t : ℝ} (hC : 0 ≤ C) (hba : b ≤ a) (ht : 1 ≤ t)
    (h : P {ω | ENNReal.ofReal t < X ω} ≤ ENNReal.ofReal (C * t ^ (-a))) :
    P {ω | ENNReal.ofReal t < X ω} ≤ ENNReal.ofReal (C * t ^ (-b)) := by
  refine h.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ hC))
  exact Real.rpow_le_rpow_of_exponent_le ht (by linarith)

theorem finite_mean_tail {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ≥0∞} (hX : Measurable X) (hfin : (∫⁻ ω, X ω ∂P) ≠ ⊤)
    {t : ℝ} (ht : 0 < t) :
    P {ω | ENNReal.ofReal t < X ω} ≤
      ENNReal.ofReal ((∫⁻ ω, X ω ∂P).toReal * t ^ (-1 : ℝ)) := by
  refine (measure_mono (show {ω | ENNReal.ofReal t < X ω} ⊆
    {ω | ENNReal.ofReal t ≤ X ω} from fun ω h => (show _ < X ω from h).le)).trans ?_
  have h := meas_ge_le_lintegral_div (μ := P) hX.aemeasurable
    (ENNReal.ofReal_pos.2 ht).ne' ENNReal.ofReal_ne_top
  rw [Real.rpow_neg_one, ← div_eq_mul_inv,
    ENNReal.ofReal_div_of_pos ht, ENNReal.ofReal_toReal hfin]
  exact h

/-- Three factors need no independence. Outer probabilities suffice. -/
theorem triple_product_tail {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y Z F : Ω → ℝ≥0∞} {a C₁ C₂ C₃ T : ℝ}
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hC₃ : 0 ≤ C₃) (hT : 1 ≤ T)
    (hX : ∀ t, T ≤ t → P {ω | ENNReal.ofReal t < X ω} ≤ ENNReal.ofReal (C₁ * t ^ (-a)))
    (hY : ∀ t, T ≤ t → P {ω | ENNReal.ofReal t < Y ω} ≤ ENNReal.ofReal (C₂ * t ^ (-a)))
    (hZ : ∀ t, T ≤ t → P {ω | ENNReal.ofReal t < Z ω} ≤ ENNReal.ofReal (C₃ * t ^ (-a)))
    (hF : ∀ᵐ ω ∂P, F ω ≤ X ω * Y ω * Z ω) :
    ∀ t, T ^ 3 ≤ t → P {ω | ENNReal.ofReal t < F ω} ≤
      ENNReal.ofReal ((C₁ + C₂ + C₃) * t ^ (-(a / 3))) := by
  intro t ht
  have hT0 : 0 < T := zero_lt_one.trans_le hT
  have ht0 : 0 < t := (pow_pos hT0 3).trans_le ht
  let r := t ^ (1 / 3 : ℝ)
  have hr : 0 < r := Real.rpow_pos_of_pos ht0 _
  have hr3 : r ^ 3 = t := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht0.le]
    norm_num
  have hTr : T ≤ r := by
    by_contra hn
    have hd := mul_pos (sub_pos.mpr (not_le.mp hn))
      (show 0 < T ^ 2 + T * r + r ^ 2 by positivity)
    nlinarith
  have hsub : P {ω | ENNReal.ofReal t < F ω} ≤
      P ({ω | ENNReal.ofReal r < X ω} ∪ {ω | ENNReal.ofReal r < Y ω} ∪
        {ω | ENNReal.ofReal r < Z ω}) := by
    apply measure_mono_ae
    filter_upwards [hF] with ω hω
    intro hbad
    by_contra h
    simp only [mem_union, mem_setOf_eq, not_or, not_lt] at h
    have hle := hω.trans (mul_le_mul' (mul_le_mul' h.1.1 h.1.2) h.2)
    have he : ENNReal.ofReal r * ENNReal.ofReal r * ENNReal.ofReal r = ENNReal.ofReal t := by
      rw [← ENNReal.ofReal_mul hr.le, ← ENNReal.ofReal_mul (mul_nonneg hr.le hr.le)]
      congr 1
      nlinarith [hr3]
    rw [he] at hle
    exact (not_lt_of_ge hle) hbad
  refine hsub.trans ((measure_union_le _ _).trans
    ((add_le_add (measure_union_le _ _) le_rfl).trans ?_))
  refine (add_le_add (add_le_add (hX r hTr) (hY r hTr)) (hZ r hTr)).trans ?_
  have hnn : 0 ≤ r ^ (-a) := Real.rpow_nonneg hr.le _
  rw [← ENNReal.ofReal_add (mul_nonneg hC₁ hnn) (mul_nonneg hC₂ hnn),
    ← ENNReal.ofReal_add (by positivity) (mul_nonneg hC₃ hnn)]
  apply le_of_eq
  congr 1
  have he : r ^ (-a) = t ^ (-(a / 3)) := by
    rw [show r = t ^ (1 / 3 : ℝ) from rfl, ← Real.rpow_mul ht0.le]
    congr 1
    ring
  rw [he]
  ring

theorem scaled_tail {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ≥0∞} {a C T K : ℝ} (hK : 0 < K) (hT : 0 < T)
    (h : ∀ t, T ≤ t → P {ω | ENNReal.ofReal t < X ω} ≤ ENNReal.ofReal (C * t ^ (-a))) :
    ∀ t, K * T ≤ t → P {ω | ENNReal.ofReal t < ENNReal.ofReal K * X ω} ≤
      ENNReal.ofReal ((C * K ^ a) * t ^ (-a)) := by
  intro t ht
  have ht0 : 0 < t := (mul_pos hK hT).trans_le ht
  have hsub : {ω | ENNReal.ofReal t < ENNReal.ofReal K * X ω} ⊆
      {ω | ENNReal.ofReal (t / K) < X ω} := by
    intro ω hω
    change ENNReal.ofReal (t / K) < X ω
    by_contra hn
    have hle := mul_le_mul' (le_rfl : ENNReal.ofReal K ≤ _) (not_lt.1 hn)
    have he : ENNReal.ofReal K * ENNReal.ofReal (t / K) = ENNReal.ofReal t := by
      rw [← ENNReal.ofReal_mul hK.le]
      congr 1
      field_simp
    rw [he] at hle
    exact not_lt_of_ge hle hω
  refine (measure_mono hsub).trans ((h (t / K) ((le_div_iff₀ hK).2 (by nlinarith))).trans ?_)
  apply le_of_eq
  congr 1
  rw [Real.div_rpow ht0.le hK.le, Real.rpow_neg hK.le, div_eq_mul_inv, inv_inv]
  ring

end CriticalFK.P08
