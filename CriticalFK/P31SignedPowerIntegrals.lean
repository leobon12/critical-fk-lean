import CriticalFK.P31SignedMeasures
import CriticalFK.P31Transport

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace CriticalFK.P31

lemma half_ae_pos (κ r : ℝ) : ∀ᵐ x ∂halfMeasure κ r, 0 < x :=
  (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioi)

lemma levy_ae_ne_zero (c r : ℝ) (skew : Bool) : ∀ᵐ x ∂levyMeasure c r skew, x ≠ 0 :=
  (withDensity_absolutelyContinuous _ _).ae_le (Measure.ae_ne volume 0)

lemma levyMeasure_split (c r : ℝ) (skew : Bool) :
    levyMeasure c r skew = halfMeasure (c * positiveWeight skew r) r +
      (halfMeasure c r).map (fun x => -x) := by
  have he : (halfMeasure c r).map (fun x => -x) = (levyMeasure c r skew).restrict (Iio 0) := by
    rw [← levyMeasure_reflect_negative c r skew, Measure.map_map measurable_neg measurable_neg]
    simp
  rw [he, ← levyMeasure_restrict_positive]
  have hs : Iio (0 : ℝ) =ᵐ[levyMeasure c r skew] (Ioi 0)ᶜ := by
    filter_upwards [levy_ae_ne_zero c r skew] with x hx
    simp only [mem_Iio, mem_compl_iff, mem_Ioi, not_lt]
    exact propext (lt_iff_le_and_ne.trans (and_iff_left hx))
  rw [Measure.restrict_congr_set hs, Measure.restrict_add_restrict_compl measurableSet_Ioi]

lemma levy_lintegral (c r : ℝ) (skew : Bool) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x ∂levyMeasure c r skew =
      (∫⁻ x, f x ∂halfMeasure (c * positiveWeight skew r) r) +
        ∫⁻ x, f (-x) ∂halfMeasure c r := by
  rw [levyMeasure_split, lintegral_add_measure, lintegral_map hf measurable_neg]

lemma half_abs_head {κ r p δ : ℝ} (hκ : 0 ≤ κ) (hδ : 0 < δ) (hp : r < p) :
    (∫⁻ x in {x : ℝ | |x| ≤ δ}, ENNReal.ofReal (|x| ^ p) ∂halfMeasure κ r) =
      ENNReal.ofReal (κ * δ ^ (p - r) / (p - r)) := by
  have hA : MeasurableSet {x : ℝ | |x| ≤ δ} := measurableSet_le measurable_abs measurable_const
  rw [← lintegral_indicator hA, ← half_head_power hκ hδ hp,
    ← lintegral_indicator measurableSet_Ioc]
  apply lintegral_congr_ae
  filter_upwards [half_ae_pos κ r] with x hx
  by_cases hxd : x ≤ δ
  · rw [indicator_of_mem (show x ∈ {x : ℝ | |x| ≤ δ} by simpa only [mem_setOf_eq, abs_of_pos hx] using hxd),
      indicator_of_mem (show x ∈ Ioc 0 δ from ⟨hx, hxd⟩), abs_of_pos hx]
  · rw [indicator_of_notMem (show x ∉ {x : ℝ | |x| ≤ δ} by simpa only [mem_setOf_eq, abs_of_pos hx] using hxd),
      indicator_of_notMem (show x ∉ Ioc 0 δ from fun h => hxd h.2)]

theorem levy_head_power {c : ℝ} (hc : 0 ≤ c) (r : Index) (skew : Bool)
    {δ p : ℝ} (hδ : 0 < δ) (hp : (r : ℝ) < p) :
    (∫⁻ x in {x : ℝ | |x| ≤ δ}, ENNReal.ofReal (|x| ^ p) ∂levyMeasure c r skew) =
      ENNReal.ofReal (c * (1 + positiveWeight skew r) * δ ^ (p - r) / (p - r)) := by
  have hA : MeasurableSet {x : ℝ | |x| ≤ δ} := measurableSet_le measurable_abs measurable_const
  have hf : Measurable fun x : ℝ => ENNReal.ofReal (|x| ^ p) := by fun_prop
  have hw : 0 ≤ positiveWeight skew r := (positiveWeight_pos skew r).le
  rw [← lintegral_indicator hA, levy_lintegral _ _ _ (hf.indicator hA)]
  have he : (fun x => {x : ℝ | |x| ≤ δ}.indicator
      (fun x => ENNReal.ofReal (|x| ^ p)) (-x)) =
      {x : ℝ | |x| ≤ δ}.indicator (fun x => ENNReal.ofReal (|x| ^ p)) := by
    funext x
    by_cases hx : |x| ≤ δ <;> simp [hx]
  rw [he, lintegral_indicator hA, lintegral_indicator hA,
    half_abs_head (mul_nonneg hc (positiveWeight_pos skew r).le) hδ hp,
    half_abs_head hc hδ hp, ← ENNReal.ofReal_add]
  · congr 1
    ring
  · positivity
  · positivity

theorem poisson_power_sum {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : Ω → Measure JumpSpace} {c : ℝ}
    (hc : 0 ≤ c) (r : Index) (skew : Bool)
    (hN : MoT.Lev.IsPoisson N (intensity c r skew) P)
    (T : ℝ≥0) {δ p : ℝ} (hδ : 0 < δ) (hp : (r : ℝ) < p) :
    (∫⁻ ω, ∫⁻ z in Ioc 0 T ×ˢ {x : ℝ | |x| ≤ δ},
      ENNReal.ofReal (|z.2| ^ p) ∂N ω ∂P) =
      ENNReal.ofReal ((T : ℝ) * c * (1 + positiveWeight skew r) *
        δ ^ (p - r) / (p - r)) := by
  have hA : MeasurableSet {x : ℝ | |x| ≤ δ} := measurableSet_le measurable_abs measurable_const
  have hf : Measurable fun z : JumpSpace => ENNReal.ofReal (|z.2| ^ p) := by fun_prop
  simp_rw [← lintegral_indicator (measurableSet_Ioc.prod hA)]
  rw [MoT.POIA.lintegral_lintegral hN (hf.indicator (measurableSet_Ioc.prod hA)),
    lintegral_indicator (measurableSet_Ioc.prod hA)]
  rw [intensity, ← Measure.prod_restrict, lintegral_prod _ hf.aemeasurable]
  simp only [Prod.snd]
  rw [lintegral_const, Measure.restrict_apply_univ, MoT.Pf.S27_F1.leb_Ioc,
    tsub_zero, levy_head_power hc r skew hδ hp]
  rw [mul_comm, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul T.coe_nonneg]
  congr 1
  ring

end CriticalFK.P31
