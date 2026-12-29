import CriticalFK.P189Scale
import CriticalFK.P188Limit
import CriticalFK.S08DefsPalm

/-! P494: the limit side on one line: the scale law, the weight of a total area, and the integral over one free area. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P494

/-- The constant of the pair law. -/
def cp : ℝ := S08.criticalPalmConstant

theorem cp_pos : 0 < cp := by unfold cp S08.criticalPalmConstant; positivity

/-- The scale law `C s⁻⁵ ds` on a set of scales. -/
def scaleLaw (J : Set ℝ) : Measure ℝ := (volume.restrict J).withDensity fun s => ENNReal.ofReal (cp * s ^ (-5 : ℤ))

/-- The weight of a pair of unit disks with total area `S`, if the scale `1/√S` lies in `J`. -/
def weight (J : Set ℝ) (S : ℝ) : ℝ≥0∞ := ENNReal.ofReal (cp / 2 * S ^ 2) * J.indicator 1 (1 / Real.sqrt S)

theorem measurable_weight {J : Set ℝ} (hJ : MeasurableSet J) : Measurable (weight J) := by
  unfold weight
  refine (by fun_prop : Measurable fun S : ℝ => ENNReal.ofReal (cp / 2 * S ^ 2)).mul ?_
  exact (measurable_one.indicator hJ).comp (by fun_prop : Measurable fun S : ℝ => 1 / Real.sqrt S)

/-- The area law of the unit disk. -/
def unitArea : Measure ℝ := volume.withDensity fun v => ENNReal.ofReal (S03.d 1 v)

theorem measurable_d1 (u : ℝ) : Measurable (S03.d u) := P189.measurable_d.comp measurable_prodMk_left

/-- Scaling of the inverse exponential density. -/
theorem d_scale {u v : ℝ} (hu : 0 < u) : S03.d 1 v = u ^ 2 * S03.d u (u ^ 2 * v) := by
  have h2 : 0 < u ^ 2 := by positivity
  unfold S03.d
  by_cases hv : 0 < v
  · rw [ite_eq_left hv, ite_eq_left (mul_pos h2 hv)]
    have h1 : -u ^ 2 / (u ^ 2 * v) = -1 ^ 2 / v := by field_simp
    rw [h1]; field_simp
  · rw [ite_eq_right hv, ite_eq_right (fun h => hv (pos_of_mul_pos_right h h2.le)), mul_zero]

theorem unitArea_scale {u : ℝ} (hu : 0 < u) {F : ℝ → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ v, F (u ^ 2 * v) ∂unitArea = ∫⁻ v, ENNReal.ofReal (S03.d u v) * F v := by
  have h2 : 0 < u ^ 2 := by positivity
  have hG : Measurable fun v : ℝ => F (u ^ 2 * v) := hF.comp (measurable_const_mul _)
  rw [unitArea, show (∫⁻ v, F (u ^ 2 * v) ∂volume.withDensity fun v => ENNReal.ofReal (S03.d 1 v)) = _ from
    lintegral_withDensity_eq_lintegral_mul volume (measurable_d1 1).ennreal_ofReal hG]
  have mG : Measurable fun v => ENNReal.ofReal (S03.d u v) * F v := (measurable_d1 u).ennreal_ofReal.mul hF
  have e : ∫⁻ v, ENNReal.ofReal (S03.d u (u ^ 2 * v)) * F (u ^ 2 * v) =
      ENNReal.ofReal |(u ^ 2)⁻¹| * ∫⁻ v, ENNReal.ofReal (S03.d u v) * F v := by
    rw [← lintegral_map mG (measurable_const_mul (u ^ 2)), Real.map_volume_mul_left h2.ne', lintegral_smul_measure, smul_eq_mul]
  have e1 : ∀ v, ENNReal.ofReal (S03.d 1 v) * F (u ^ 2 * v) =
      ENNReal.ofReal (u ^ 2) * (ENNReal.ofReal (S03.d u (u ^ 2 * v)) * F (u ^ 2 * v)) := fun v => by
    rw [d_scale hu, ENNReal.ofReal_mul h2.le, mul_assoc]
  simp only [Pi.mul_apply]
  simp_rw [e1]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, e, ← mul_assoc, abs_of_pos (inv_pos.2 h2), ← ENNReal.ofReal_mul h2.le,
    mul_inv_cancel₀ h2.ne', ENNReal.ofReal_one, one_mul]

/-- **One free area.** The other area `a` and the size `u` of the free disk are fixed; the scale is integrated. -/
theorem free_area {J : Set ℝ} (hJ : MeasurableSet J) (hJ0 : J ⊆ Ioi 0) {a u : ℝ} (ha : 0 ≤ a) (hu : 0 < u) {F : ℝ → ℝ≥0∞}
    (hF : Measurable F) : ∫⁻ v, weight J (a + u ^ 2 * v) * F (1 / Real.sqrt (a + u ^ 2 * v)) ∂unitArea =
      ∫⁻ t, ENNReal.ofReal (S03.d (t * u) (1 - t ^ 2 * a)) * F t ∂scaleLaw J := by
  have ms : Measurable fun S : ℝ => 1 / Real.sqrt S := by fun_prop
  have mI : Measurable (J.indicator (1 : ℝ → ℝ≥0∞)) := measurable_one.indicator hJ
  have m1 : Measurable fun v : ℝ => weight J (a + v) * F (1 / Real.sqrt (a + v)) :=
    ((measurable_weight hJ).comp (measurable_const_add a)).mul (hF.comp (ms.comp (measurable_const_add a)))
  rw [unitArea_scale hu m1]
  have e := P189.line_change (a := a) (u := u) ha (C := cp) fun t => J.indicator 1 t * F t
  have hd0 : ∀ x y, 0 ≤ S03.d x y := P188.d_nonneg
  have e1 : ∀ v, ENNReal.ofReal (S03.d u v) * (weight J (a + v) * F (1 / Real.sqrt (a + v))) =
      ENNReal.ofReal ((cp / 2) * (a + v) ^ 2 * S03.d u v) *
        (J.indicator 1 (1 / Real.sqrt (a + v)) * F (1 / Real.sqrt (a + v))) := fun v => by
    have := cp_pos
    rw [ENNReal.ofReal_mul (by positivity), weight]; ring
  simp_rw [e1]
  have hG : Measurable fun t : ℝ => ENNReal.ofReal (S03.d (t * u) (1 - t ^ 2 * a)) * F t := (measurable_d1' a u).ennreal_ofReal.mul hF
  have hw : Measurable fun s : ℝ => ENNReal.ofReal (cp * s ^ (-5 : ℤ)) := by fun_prop
  rw [e, scaleLaw, show (∫⁻ t, ENNReal.ofReal (S03.d (t * u) (1 - t ^ 2 * a)) * F t ∂(volume.restrict J).withDensity
    fun s => ENNReal.ofReal (cp * s ^ (-5 : ℤ))) = _ from lintegral_withDensity_eq_lintegral_mul _ hw hG, ← lintegral_indicator hJ]
  refine lintegral_congr fun t => ?_
  by_cases ht : t ∈ J
  · have ht0 : 0 < t := hJ0 ht
    rw [indicator_of_mem ht, indicator_of_mem ht, ite_eq_left ht0, Pi.one_apply, one_mul, Pi.mul_apply,
      ENNReal.ofReal_mul (by have := cp_pos; positivity), mul_assoc]
  · rw [indicator_of_notMem ht, indicator_of_notMem ht, zero_mul, mul_zero]
where
  measurable_d1' (a u : ℝ) : Measurable fun t : ℝ => S03.d (t * u) (1 - t ^ 2 * a) :=
    P189.measurable_d.comp ((measurable_id.mul_const u).prodMk (by fun_prop))

/-- The bound for one free disk of size one. -/
theorem weight_bound {J : Set ℝ} (hJ : MeasurableSet J) {a₀ : ℝ} (h0 : 0 < a₀) (hJ0 : ∀ t ∈ J, a₀ ≤ t) {a : ℝ} (ha : 0 ≤ a) :
    ∫⁻ v, weight J (a + v) ∂unitArea ≤ ENNReal.ofReal (4 * Real.exp (-2) / a₀ ^ 2) * scaleLaw J univ := by
  have e := free_area hJ (fun t ht => h0.trans_le (hJ0 t ht)) ha one_pos (F := fun _ => 1) measurable_const
  simp only [one_pow, one_mul, mul_one] at e
  rw [e, ← lintegral_const]
  refine lintegral_mono_ae ?_
  have : ∀ᵐ t ∂scaleLaw J, t ∈ J := (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem hJ)
  exact this.mono fun t ht => ENNReal.ofReal_le_ofReal (P188.d_le h0 (hJ0 t ht))

theorem scaleLaw_finite {J : Set ℝ} (hJ : MeasurableSet J) {a b : ℝ} (ha : 0 < a) (h : J ⊆ Icc a b) : IsFiniteMeasure (scaleLaw J) := by
  refine ⟨?_⟩
  rw [scaleLaw, withDensity_apply _ .univ, Measure.restrict_univ]
  calc _ ≤ ∫⁻ _ in J, ENNReal.ofReal (cp * a ^ (-5 : ℤ)) := by
        refine setLIntegral_mono' hJ fun s hs => ENNReal.ofReal_le_ofReal ?_
        have hs0 : a ≤ s := (h hs).1
        refine mul_le_mul_of_nonneg_left ?_ cp_pos.le
        rw [zpow_neg, zpow_neg]
        norm_cast
        gcongr
    _ < ⊤ := by
        rw [setLIntegral_const]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ((measure_mono h).trans_lt (by simp))

end CriticalFK.P494
