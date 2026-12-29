import CriticalFK.P31HalfTransport

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace CriticalFK.P31

lemma half_scale_tail {κ r a δ : ℝ} (hκ : 0 ≤ κ) (hr : 0 < r)
    (ha : 0 < a) (hδ : 0 < δ) :
    ((halfMeasure κ r).map (fun x => a * x)) (Ioi δ) =
      (ENNReal.ofReal (a ^ r) • halfMeasure κ r) (Ioi δ) := by
  rw [Measure.map_apply (by fun_prop) measurableSet_Ioi]
  have he : (fun x : ℝ => a * x) ⁻¹' Ioi δ = Ioi (δ / a) := by
    ext x
    change δ < a * x ↔ δ / a < x
    rw [div_lt_iff₀ ha, mul_comm]
  rw [he, half_tail_mass hκ hr (div_pos hδ ha), Measure.smul_apply,
    smul_eq_mul, half_tail_mass hκ hr hδ, ← ENNReal.ofReal_mul (Real.rpow_nonneg ha.le _)]
  congr 1
  rw [Real.div_rpow hδ.le ha.le, Real.rpow_neg ha.le]
  field_simp

lemma half_scale {κ r a : ℝ} (hκ : 0 ≤ κ) (hr : 0 < r) (ha : 0 < a) :
    (halfMeasure κ r).map (fun x => a * x) =
      ENNReal.ofReal (a ^ r) • halfMeasure κ r := by
  apply measure_ext_positive_tails
  · apply (ae_map_iff (by fun_prop : Measurable fun x : ℝ => a * x).aemeasurable
      (measurableSet_lt measurable_const measurable_id)).mpr
    exact (half_ae_pos κ r).mono fun x hx => mul_pos ha hx
  · apply ae_iff.mpr
    rw [Measure.smul_apply, (ae_iff.mp (half_ae_pos κ r)), smul_zero]
  · intro δ hδ
    rw [half_scale_tail hκ hr ha hδ, Measure.smul_apply, smul_eq_mul,
      half_tail_mass hκ hr hδ]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  · exact fun δ hδ => half_scale_tail hκ hr ha hδ

lemma levy_scale {c a : ℝ} (hc : 0 ≤ c) (r : Index) (skew : Bool) (ha : 0 < a) :
    (levyMeasure c r skew).map (fun x => a * x) =
      ENNReal.ofReal (a ^ (r : ℝ)) • levyMeasure c r skew := by
  have hr : 0 < (r : ℝ) := lt_of_lt_of_le zero_lt_one r.property.1
  have hm : Measurable fun x : ℝ => a * x := by fun_prop
  rw [levyMeasure_split, Measure.map_add _ _ hm,
    half_scale (mul_nonneg hc (positiveWeight_pos skew r).le) hr ha,
    Measure.map_map hm measurable_neg, smul_add]
  congr 1
  rw [← Measure.map_smul _ measurable_neg.aemeasurable, ← half_scale hc hr ha, Measure.map_map measurable_neg hm]
  congr 1
  funext x
  simp

lemma leb_scale_map {a : ℝ≥0} (ha : 0 < a) :
    MoT.Lev.leb.map (fun t => a * t) = (a : ℝ≥0∞)⁻¹ • MoT.Lev.leb := by
  ext A hA
  rw [Measure.map_apply (by fun_prop) hA, Measure.smul_apply, smul_eq_mul,
    MoT.Pf.S27_F1.leb_apply (hA.preimage (by fun_prop)), MoT.Pf.S27_F1.leb_apply hA]
  have har : (0 : ℝ) < a := ha
  have he : Real.toNNReal ⁻¹' ((fun t => a * t) ⁻¹' A) ∩ Ici 0 =
      (fun x : ℝ => (a : ℝ) * x) ⁻¹' (Real.toNNReal ⁻¹' A ∩ Ici 0) := by
    ext x
    simp only [mem_inter_iff, mem_preimage, mem_Ici,
      Real.toNNReal_mul a.coe_nonneg, Real.toNNReal_coe, mul_nonneg_iff_of_pos_left har]
  rw [he, Real.volume_preimage_mul_left har.ne', abs_of_pos (inv_pos.mpr har),
    ENNReal.ofReal_inv_of_pos har, ENNReal.ofReal_coe_nnreal]

end CriticalFK.P31
