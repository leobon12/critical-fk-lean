import CriticalFK.P31MeasureScaling

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace CriticalFK.P31

def scaleAtoms (t : ℝ≥0) (a : ℝ) (ν : Measure JumpSpace) : Measure JumpSpace :=
  ν.map (fun z => (z.1 / t, a * z.2))

lemma measurable_scaleAtoms (t : ℝ≥0) (a : ℝ) : Measurable (scaleAtoms t a) := by
  apply Measure.measurable_map
  fun_prop

lemma scale_intensity {c a : ℝ} (hc : 0 ≤ c) (r : Index) (skew : Bool)
    {t : ℝ≥0} (ht : 0 < t) (ha : 0 < a) (he : a ^ (r : ℝ) = (t : ℝ)⁻¹) :
    scaleAtoms t a (intensity c r skew) = intensity c r skew := by
  change (MoT.Lev.leb.prod (levyMeasure c r skew)).map
    (Prod.map (fun s => s / t) (fun x => a * x)) = _
  rw [← Measure.map_prod_map _ _ (by fun_prop) (by fun_prop)]
  have htmap : MoT.Lev.leb.map (fun s => s / t) = (t : ℝ≥0∞) • MoT.Lev.leb := by
    have h := leb_scale_map (inv_pos.mpr ht)
    simpa only [div_eq_mul_inv, mul_comm, ENNReal.coe_inv ht.ne', inv_inv] using h
  rw [htmap, levy_scale hc r skew ha, Measure.prod_smul_left,
    Measure.prod_smul_right, smul_smul, he, ENNReal.ofReal_inv_of_pos (show (0 : ℝ) < t from ht),
    ENNReal.ofReal_coe_nnreal, ENNReal.mul_inv_cancel (by exact_mod_cast ht.ne') ENNReal.coe_ne_top,
    one_smul]
  rfl

lemma scale_poisson {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → Measure JumpSpace} {c a : ℝ} (hc : 0 ≤ c) (r : Index) (skew : Bool)
    (hN : MoT.Lev.IsPoisson N (intensity c r skew) P)
    {t : ℝ≥0} (ht : 0 < t) (ha : 0 < a) (he : a ^ (r : ℝ) = (t : ℝ)⁻¹) :
    MoT.Lev.IsPoisson (fun ω => scaleAtoms t a (N ω)) (intensity c r skew) P := by
  have h := MoT.POIA.isPoisson_map hN
    (show Measurable (fun z : JumpSpace => (z.1 / t, a * z.2)) by fun_prop)
  change MoT.Lev.IsPoisson _ (scaleAtoms t a (intensity c r skew)) P at h
  rwa [scale_intensity hc r skew ht ha he] at h

lemma cutoffSum_scale (ν : Measure JumpSpace) {t : ℝ≥0} (ht : 0 < t)
    {a : ℝ} (ha : 0 < a) (δ : ℝ) :
    cutoffSum (scaleAtoms t a ν) δ 1 = a * cutoffSum ν (δ / a) t := by
  have hp : (fun z : JumpSpace => (z.1 / t, a * z.2)) ⁻¹' (Ioc 0 1 ×ˢ Ioi δ) =
      Ioc 0 t ×ˢ Ioi (δ / a) := by
    ext z
    simp only [mem_preimage, mem_prod, mem_Ioc, mem_Ioi, div_pos_iff_of_pos_right ht,
      div_le_one ht, div_lt_iff₀ ha]
    rw [mul_comm a]
  have hn : (fun z : JumpSpace => (z.1 / t, a * z.2)) ⁻¹' (Ioc 0 1 ×ˢ Iio (-δ)) =
      Ioc 0 t ×ˢ Iio (-(δ / a)) := by
    ext z
    simp only [mem_preimage, mem_prod, mem_Ioc, mem_Iio, div_pos_iff_of_pos_right ht,
      div_le_one ht, ← neg_div, lt_div_iff₀ ha]
    rw [mul_comm a]
  have hg : Measurable (fun z : JumpSpace => (z.1 / t, a * z.2)) := by fun_prop
  unfold cutoffSum scaleAtoms
  rw [setLIntegral_map (measurableSet_Ioc.prod measurableSet_Ioi) (by fun_prop) hg,
    setLIntegral_map (measurableSet_Ioc.prod measurableSet_Iio) (by fun_prop) hg, hp, hn]
  simp only [← mul_neg, ENNReal.ofReal_mul ha.le]
  rw [lintegral_const_mul _ (by fun_prop), lintegral_const_mul _ (by fun_prop),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal ha.le]
  ring

end CriticalFK.P31
