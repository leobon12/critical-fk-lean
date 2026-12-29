import CriticalFK.S09StatementsReservoir
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! P189, page 84: the density of the scale, and the change of variables `t = 1/√(a+v)`. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal Classical
namespace CriticalFK.P189

theorem density_scale {s u a : ℝ} (hs : 0 < s) :
    s ^ (-2 : ℤ) * S03.d (u / s) (s ^ (-2 : ℤ) - a) = S03.d u (1 - s ^ 2 * a) := by
  have h2 : 0 < s ^ 2 := by positivity
  have e : 1 - s ^ 2 * a = s ^ 2 * (s ^ (-2 : ℤ) - a) := by
    rw [zpow_neg]; norm_cast; field_simp
  rw [e]
  generalize s ^ (-2 : ℤ) - a = v
  unfold S03.d
  by_cases hv : 0 < v
  · rw [ite_eq_left hv, ite_eq_left (mul_pos h2 hv)]
    have h1 : -(u / s) ^ 2 / v = -u ^ 2 / (s ^ 2 * v) := by field_simp
    rw [h1, zpow_neg]
    norm_cast
    field_simp
  · rw [ite_eq_right hv, ite_eq_right (fun h => hv (pos_of_mul_pos_right h h2.le |> fun h => h)), mul_zero]

theorem ScaleDensityIdentity_of : CriticalFK.S09.ScaleDensityIdentity :=
  fun _ _ _ hs _ => density_scale hs

theorem measurable_d : Measurable (fun p : ℝ × ℝ => S03.d p.1 p.2) := by
  unfold S03.d
  exact Measurable.ite (measurableSet_lt measurable_const measurable_snd) (by fun_prop) measurable_const

/-- The change of variables on one line. -/
theorem line_change {a u : ℝ} (ha : 0 ≤ a) {C : ℝ} (F : ℝ → ℝ≥0∞) :
    ∫⁻ v, ENNReal.ofReal ((C / 2) * (a + v) ^ 2 * S03.d u v) * F (1 / Real.sqrt (a + v)) =
      ∫⁻ t, (if 0 < t then ENNReal.ofReal (C * t ^ (-5 : ℤ) * S03.d (t * u) (1 - t ^ 2 * a)) else 0) * F t := by
  let f : ℝ → ℝ := fun t => t ^ (-2 : ℤ) - a
  have hf : ∀ t ∈ Ioi (0 : ℝ), HasDerivWithinAt f (-2 * t ^ (-3 : ℤ)) (Ioi 0) t := fun t ht => by
    have h := (hasDerivAt_zpow (-2) t (Or.inl (ne_of_gt ht))).sub_const a
    refine (HasDerivAt.hasDerivWithinAt ?_)
    convert h using 1
    norm_num
  have hinj : InjOn f (Ioi 0) := by
    intro x hx y hy h
    have hx' : (0 : ℝ) < x := hx
    have hy' : (0 : ℝ) < y := hy
    have h1 : x ^ (-2 : ℤ) = y ^ (-2 : ℤ) := by simpa [f] using h
    rw [zpow_neg, zpow_neg, inv_inj] at h1
    norm_cast at h1
    exact (pow_left_inj₀ hx'.le hy'.le two_ne_zero).1 h1
  have himg : f '' Ioi 0 = Ioi (-a) := by
    ext v
    constructor
    · rintro ⟨t, ht, rfl⟩
      have ht' : (0 : ℝ) < t := ht
      have : 0 < t ^ (-2 : ℤ) := by positivity
      simp only [f, mem_Ioi]; linarith
    · intro hv
      have hv' : 0 < a + v := by have : -a < v := hv; linarith
      refine ⟨1 / Real.sqrt (a + v), by simp only [mem_Ioi]; positivity, ?_⟩
      simp only [f]
      rw [zpow_neg, one_div, inv_zpow, inv_inv]
      norm_cast
      rw [Real.sq_sqrt hv'.le]; ring
  have h0 : ∫⁻ v, ENNReal.ofReal ((C / 2) * (a + v) ^ 2 * S03.d u v) * F (1 / Real.sqrt (a + v)) =
      ∫⁻ v in f '' Ioi 0, ENNReal.ofReal ((C / 2) * (a + v) ^ 2 * S03.d u v) * F (1 / Real.sqrt (a + v)) := by
    rw [himg, ← lintegral_indicator measurableSet_Ioi]
    refine lintegral_congr fun v => ?_
    by_cases hv : v ∈ Ioi (-a)
    · rw [indicator_of_mem hv]
    · rw [indicator_of_notMem hv]
      have : ¬ 0 < v := fun h => hv (show -a < v by linarith)
      simp [S03.d, this]
  rw [h0, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi hf hinj,
    ← lintegral_indicator measurableSet_Ioi]
  refine lintegral_congr fun t => ?_
  by_cases ht : t ∈ Ioi (0 : ℝ)
  · have ht' : (0 : ℝ) < t := ht
    rw [indicator_of_mem ht, ite_eq_left ht', ← mul_assoc, ← ENNReal.ofReal_mul (abs_nonneg _)]
    have e1 : a + f t = t ^ (-2 : ℤ) := by simp only [f]; ring
    have e2 : 1 / Real.sqrt (t ^ (-2 : ℤ)) = t := by
      have : t ^ (-2 : ℤ) = (t⁻¹) ^ 2 := by rw [zpow_neg, inv_pow]; norm_cast
      rw [this, Real.sqrt_sq (by positivity), one_div, inv_inv]
    have e3 := density_scale (s := t) (u := t * u) (a := a) ht'
    rw [mul_div_cancel_left₀ _ ht'.ne'] at e3
    rw [e1, e2]
    congr 2
    rw [← e3, abs_mul, abs_of_pos (show (0 : ℝ) < t ^ (-3 : ℤ) by positivity)]
    have e4 : f t = t ^ (-2 : ℤ) - a := rfl
    rw [e4]
    norm_num
    have e5 : t ^ (-5 : ℤ) = t ^ (-3 : ℤ) * t ^ (-2 : ℤ) := by rw [← zpow_add₀ ht'.ne']; norm_num
    norm_num at e5
    rw [e5]
    ring
  · rw [indicator_of_notMem ht, ite_eq_right (show ¬ 0 < t from ht), zero_mul]

section
variable {O : Type} [MeasurableSpace O] {a u : O → ℝ}

theorem measurable_before (ha : Measurable a) (hu : Measurable u) (C : ℝ) :
    Measurable (fun x : O × ℝ => ENNReal.ofReal ((C / 2) * (a x.1 + x.2) ^ 2 * S03.d (u x.1) x.2)) :=
  ENNReal.measurable_ofReal.comp (((((ha.comp measurable_fst).add measurable_snd).pow_const 2).const_mul _).mul
    (measurable_d.comp ((hu.comp measurable_fst).prodMk measurable_snd)))

theorem measurable_after (ha : Measurable a) (hu : Measurable u) (C : ℝ) :
    Measurable (fun x : O × ℝ => if 0 < x.2 then ENNReal.ofReal
      (C * x.2 ^ (-5 : ℤ) * S03.d (x.2 * u x.1) (1 - x.2 ^ 2 * a x.1)) else 0) := by
  have hz : Measurable (fun x : O × ℝ => x.2 ^ (-5 : ℤ)) := by fun_prop
  exact Measurable.ite (measurableSet_lt measurable_const measurable_snd)
    (ENNReal.measurable_ofReal.comp ((hz.const_mul _).mul (measurable_d.comp
      ((measurable_snd.mul (hu.comp measurable_fst)).prodMk
        (measurable_const.sub ((measurable_snd.pow_const 2).mul (ha.comp measurable_fst))))))) measurable_const

/-- A change of variables on each line gives one for the product. -/
theorem fibre_change (ρ : Measure O) [IsFiniteMeasure ρ] {g₁ g₂ : O × ℝ → ℝ≥0∞} {τ : O × ℝ → ℝ}
    (h₁ : Measurable g₁) (h₂ : Measurable g₂) (hτ : Measurable τ)
    (h : ∀ o, ∀ F : ℝ → ℝ≥0∞, ∫⁻ v, g₁ (o, v) * F (τ (o, v)) = ∫⁻ t, g₂ (o, t) * F t) :
    ((ρ.prod volume).withDensity g₁).map (fun x => (x.1, τ x)) = (ρ.prod volume).withDensity g₂ := by
  have hT : Measurable (fun x : O × ℝ => (x.1, τ x)) := measurable_fst.prodMk hτ
  refine Measure.ext_of_lintegral _ fun F hF => ?_
  have hF' : Measurable (fun x : O × ℝ => F (x.1, τ x)) := hF.comp hT
  rw [lintegral_map hF hT, lintegral_withDensity_eq_lintegral_mul _ h₁ hF',
    lintegral_withDensity_eq_lintegral_mul _ h₂ hF, lintegral_prod _ (h₁.mul hF').aemeasurable,
    lintegral_prod _ (h₂.mul hF).aemeasurable]
  exact lintegral_congr fun o => h o (fun t => F (o, t))

end

theorem ScaleDisintegration_of : CriticalFK.S09.ScaleDisintegration := by
  intro O _ ρ _ a u ha hu h0 C
  have h1 := measurable_before ha hu C
  have h2 := measurable_after ha hu C
  have h3 : Measurable (fun x : O × ℝ => 1 / Real.sqrt (a x.1 + x.2)) := ((ha.comp measurable_fst).add measurable_snd).sqrt.const_div 1
  clear_value C
  refine fibre_change ρ h1 h2 h3 ?_
  intro o F
  exact line_change (u := u o) (C := C) (h0 o).1 F

theorem U5_18c_of : CriticalFK.S09.U5_18c := ⟨ScaleDensityIdentity_of, ScaleDisintegration_of⟩

end CriticalFK.P189
