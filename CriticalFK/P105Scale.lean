import CriticalFK.S05DefsStable

/-! P105: scaling of a homogeneous density on the quadrant. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace CriticalFK.P105
open CriticalFK.S05

theorem scale_Ioi {c : ℝ} (hc : 0 < c) (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ x in Ioi (0:ℝ), f (c * x) = ENNReal.ofReal c⁻¹ * ∫⁻ x in Ioi (0:ℝ), f x := by
  have h := Real.smul_map_volume_mul_left hc.ne'
  have hm : Measurable fun x : ℝ => c * x := measurable_const_mul c
  have e : (volume : Measure ℝ).map (fun x => c * x) = ENNReal.ofReal c⁻¹ • volume := by
    have h2 := Real.map_volume_mul_left hc.ne'
    rwa [abs_of_pos (inv_pos.2 hc)] at h2
  rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioi, ← smul_eq_mul, ← lintegral_smul_measure, ← e,
    lintegral_map (hf.indicator measurableSet_Ioi) hm]
  refine lintegral_congr fun x => ?_
  have : c * x ∈ Ioi (0:ℝ) ↔ x ∈ Ioi (0:ℝ) := by simp [hc]
  by_cases hx : x ∈ Ioi (0:ℝ)
  · rw [indicator_of_mem hx, indicator_of_mem (this.2 hx)]
  · rw [indicator_of_notMem hx, indicator_of_notMem fun h => hx (this.1 h)]

theorem scale_pair {c : ℝ} (hc : 0 < c) (K : ℝ × ℝ → ℝ≥0∞) (hK : Measurable K) :
    ∫⁻ x in Ioi (0:ℝ), ∫⁻ y in Ioi (0:ℝ), K (c * x, c * y) =
      ENNReal.ofReal c⁻¹ * (ENNReal.ofReal c⁻¹ * ∫⁻ x in Ioi (0:ℝ), ∫⁻ y in Ioi (0:ℝ), K (x, y)) := by
  have m1 : Measurable fun x : ℝ => ∫⁻ y in Ioi (0:ℝ), K (x, y) := hK.lintegral_prod_right'
  have e1 : ∀ x : ℝ, ∫⁻ y in Ioi (0:ℝ), K (c * x, c * y) = ENNReal.ofReal c⁻¹ * ∫⁻ y in Ioi (0:ℝ), K (c * x, y) :=
    fun x => scale_Ioi hc (fun y => K (c * x, y)) (hK.comp measurable_prodMk_left)
  simp only [e1]
  refine (lintegral_const_mul _ (m1.comp (measurable_const_mul c))).trans ?_
  congr 1
  exact scale_Ioi hc (fun x => ∫⁻ y in Ioi (0:ℝ), K (x, y)) m1

theorem meas_dens (C p : ℝ) : Measurable fun z : ℝ × ℝ => ENNReal.ofReal (C * (z.1 + z.2) ^ p) :=
  (((measurable_fst.add measurable_snd).pow_const p).const_mul C).ennreal_ofReal

theorem split_integral (γ C : ℝ) (f : ℝ × ℝ → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ z, f z ∂splitIntensity γ C =
      ∫⁻ x in Ioi (0:ℝ), ∫⁻ y in Ioi (0:ℝ), ENNReal.ofReal (C * (x + y) ^ (-1 - index γ)) * f (x, y) := by
  have hset : positiveSplits = Ioi (0:ℝ) ×ˢ Ioi (0:ℝ) := by ext z; rfl
  have mw := meas_dens C (-1 - index γ)
  have h : ∫⁻ z, f z ∂splitIntensity γ C =
      ∫⁻ z in positiveSplits, ENNReal.ofReal (C * (z.1 + z.2) ^ (-1 - index γ)) * f z :=
    lintegral_withDensity_eq_lintegral_mul _ mw hf
  rw [h, hset, Measure.volume_eq_prod, ← Measure.prod_restrict]
  exact lintegral_prod _ (mw.mul hf).aemeasurable

theorem const_pair (k : ℝ≥0∞) (K : ℝ × ℝ → ℝ≥0∞) (hK : Measurable K) :
    k * ∫⁻ x in Ioi (0:ℝ), ∫⁻ y in Ioi (0:ℝ), K (x, y) = ∫⁻ x in Ioi (0:ℝ), ∫⁻ y in Ioi (0:ℝ), k * K (x, y) := by
  rw [← lintegral_const_mul _ hK.lintegral_prod_right']
  exact lintegral_congr fun x => (lintegral_const_mul _ (hK.comp measurable_prodMk_left)).symm

theorem scale_const {b C : ℝ} (hb : 0 < b) (p : ℝ) {s : ℝ} (hs : 0 < s) (w : ℝ≥0∞) :
    ENNReal.ofReal b * (ENNReal.ofReal b * (ENNReal.ofReal (C * (b * s) ^ p) * w)) =
      ENNReal.ofReal (b * b * C * b ^ p * s ^ p) * w := by
  rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul hb.le, ← ENNReal.ofReal_mul (mul_nonneg hb.le hb.le), Real.mul_rpow hb.le hs.le]
  congr 2
  ring

theorem scale_density' {c : ℝ} (hc : 0 < c) (C p : ℝ) (f : ℝ × ℝ → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ x in Ioi (0:ℝ), ∫⁻ y in Ioi (0:ℝ), ENNReal.ofReal (C * (x + y) ^ p) * f (c * x, c * y) =
      ∫⁻ x in Ioi (0:ℝ), ∫⁻ y in Ioi (0:ℝ), ENNReal.ofReal (c⁻¹ * c⁻¹ * C * c⁻¹ ^ p * (x + y) ^ p) * f (x, y) := by
  have hb : 0 < c⁻¹ := inv_pos.2 hc
  generalize hbb : c⁻¹ = b at hb
  have mK : Measurable fun q : ℝ × ℝ => ENNReal.ofReal (C * (b * (q.1 + q.2)) ^ p) * f q :=
    ((((((measurable_fst.add measurable_snd).const_mul b).pow_const p).const_mul C).ennreal_ofReal)).mul hf
  have h := scale_pair hc _ mK
  rw [hbb, const_pair _ _ mK, const_pair _ _ (mK.const_mul _)] at h
  have e : ∀ x y : ℝ, b * (c * x + c * y) = x + y := fun x y => by rw [← hbb, ← mul_add, inv_mul_cancel_left₀ hc.ne']
  simp only [e] at h
  refine h.trans ?_
  refine setLIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
  have hx' : 0 < x := hx
  refine setLIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
  have hy' : 0 < y := hy
  exact scale_const (C := C) hb p (s := x + y) (add_pos hx' hy') (f (x, y))

theorem scale_density {c C : ℝ} (hc : 0 < c) (hC : 0 < C) (γ : ℝ) : ∃ C' : ℝ, 0 < C' ∧
    ∀ f : ℝ × ℝ → ℝ≥0∞, Measurable f →
    ∫⁻ x in Ioi (0:ℝ), ∫⁻ y in Ioi (0:ℝ), ENNReal.ofReal (C * (x + y) ^ (-1 - index γ)) * f (c * x, c * y) =
      ∫⁻ z, f z ∂splitIntensity γ C' := by
  have hb : 0 < c⁻¹ := inv_pos.2 hc
  exact ⟨c⁻¹ * c⁻¹ * C * c⁻¹ ^ (-1 - index γ), mul_pos (mul_pos (mul_pos hb hb) hC) (Real.rpow_pos_of_pos hb _),
    fun f hf => (scale_density' hc C _ f hf).trans (split_integral γ _ f hf).symm⟩

end CriticalFK.P105
