import CriticalFK.P31TailExt

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace CriticalFK.P31

lemma powerTransport_gt {w r x δ : ℝ} (hw : 0 < w) (hr : 0 < r)
    (hx : 0 < x) (hδ : 0 < δ) :
    δ < (w * x / r) ^ (1 / r) ↔ r * δ ^ r / w < x := by
  have hb : 0 < w * x / r := div_pos (mul_pos hw hx) hr
  have hp : ((w * x / r) ^ (1 / r)) ^ r = w * x / r := by
    rw [← Real.rpow_mul hb.le, one_div_mul_cancel hr.ne', Real.rpow_one]
  rw [← Real.rpow_lt_rpow_iff hδ.le (Real.rpow_nonneg hb.le _) hr, hp,
    lt_div_iff₀ hr, div_lt_iff₀ hw]
  constructor <;> intro h <;> nlinarith

lemma half_powerTransport_tail {c w r δ : ℝ} (hc : 0 ≤ c) (hw : 0 < w)
    (hr : 0 < r) (hδ : 0 < δ) :
    (halfMeasure c 1).map (fun x => (w * x / r) ^ (1 / r)) (Ioi δ) =
      halfMeasure (c * w) r (Ioi δ) := by
  rw [Measure.map_apply (by fun_prop) measurableSet_Ioi]
  have he : (fun x : ℝ => (w * x / r) ^ (1 / r)) ⁻¹' Ioi δ =ᵐ[halfMeasure c 1]
      Ioi (r * δ ^ r / w) := by
    filter_upwards [half_ae_pos c 1] with x hx
    exact propext (powerTransport_gt hw hr hx hδ)
  rw [measure_congr he, half_tail_mass hc zero_lt_one (div_pos
      (mul_pos hr (Real.rpow_pos_of_pos hδ _)) hw),
    half_tail_mass (mul_nonneg hc hw.le) hr hδ]
  congr 1
  rw [Real.rpow_neg_one, div_one, Real.rpow_neg hδ.le]
  field_simp

lemma half_powerTransport {c w r : ℝ} (hc : 0 ≤ c) (hw : 0 < w) (hr : 0 < r) :
    (halfMeasure c 1).map (fun x => (w * x / r) ^ (1 / r)) = halfMeasure (c * w) r := by
  apply measure_ext_positive_tails
  · apply (ae_map_iff (by fun_prop : Measurable fun x : ℝ => (w * x / r) ^ (1 / r)).aemeasurable
      (measurableSet_lt measurable_const measurable_id)).mpr
    filter_upwards [half_ae_pos c 1] with x hx
    exact Real.rpow_pos_of_pos (div_pos (mul_pos hw hx) hr) _
  · exact half_ae_pos _ _
  · intro δ hδ
    rw [half_powerTransport_tail hc hw hr hδ, half_tail_mass (mul_nonneg hc hw.le) hr hδ]
    exact ENNReal.ofReal_ne_top
  · exact fun _ hδ => half_powerTransport_tail hc hw hr hδ

end CriticalFK.P31
