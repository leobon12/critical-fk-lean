import CriticalFK.P63GoodPaths

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Real

namespace CriticalFK.P63
open MoT MoT.S04B2 MoT.Pf.S24_N7 MoT.S06O2

theorem lintegral_div_sqrt_two {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ u : ℝ, f (u / √2) = ENNReal.ofReal (√2) * ∫⁻ u : ℝ, f u := by
  have hm : (volume : Measure ℝ).map (fun u : ℝ => u / √2) =
      ENNReal.ofReal (√2) • volume := by
    simpa only [div_eq_mul_inv, mul_comm, inv_inv, abs_of_nonneg (Real.sqrt_nonneg 2)]
      using Real.map_volume_mul_left (a := (√2)⁻¹) (inv_ne_zero sqrt_two_pos.ne')
  rw [← lintegral_map (g := fun u : ℝ => u / √2) hf (measurable_id.div_const (Real.sqrt 2)), hm, lintegral_smul_measure,
    smul_eq_mul]

theorem map_maxInt_scale (a : ℝ) :
    (maxInt 2 (√2 * a)).map (fun u => u / √2) = maxInt 1 a := by
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  have hd (v c : ℝ) : Measurable fun u : ℝ =>
      ENNReal.ofReal (2 * c / v * Real.exp (-(2 * c / v) * u)) := by fun_prop
  have hf' : Measurable fun u : ℝ => f (u / √2) := hf.comp (measurable_id.div_const _)
  rw [lintegral_map (g := fun u : ℝ => u / √2) hf (measurable_id.div_const (Real.sqrt 2)), maxInt, maxInt,
    lintegral_withDensity_eq_lintegral_mul _ (hd 2 (√2 * a)) hf',
    lintegral_withDensity_eq_lintegral_mul _ (hd 1 a) hf]
  let g : ℝ → ℝ≥0∞ := fun u => ENNReal.ofReal (√2 * a * Real.exp (-(2 * a) * u)) * f u
  have mg : Measurable g := (by fun_prop : Measurable fun u : ℝ =>
    ENNReal.ofReal (√2 * a * Real.exp (-(2 * a) * u))).mul hf
  calc
    _ = ∫⁻ u : ℝ, g (u / √2) := by
      refine lintegral_congr fun u => ?_
      have h1 : 2 * (√2 * a) / 2 = √2 * a := by ring
      have h2 : -(√2 * a) * u = -(2 * a) * (u / √2) := by
        field_simp [sqrt_two_pos.ne']
        rw [sqrt_two_sq]
        ring
      simp only [g, Pi.mul_apply, h1, h2]
    _ = ENNReal.ofReal (√2) * ∫⁻ u : ℝ, g u := lintegral_div_sqrt_two mg
    _ = _ := by
      rw [← lintegral_const_mul _ mg]
      refine lintegral_congr fun u => ?_
      dsimp [g]
      rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.sqrt_nonneg 2)]
      congr 2
      have h : √2 * (√2 * a) = 2 * a := by
        rw [← mul_assoc, ← pow_two, sqrt_two_sq]
      simp only [div_one, ← mul_assoc, h]

theorem mp_exc_scale (a : ℝ) :
    MeasurePreserving (fun q : TwoSided × ℝ => (q.1, q.2 / √2))
      (excM 2 (√2 * a)) (excM 1 a) :=
  (MeasurePreserving.id _).prod ⟨measurable_id.div_const (Real.sqrt 2), map_maxInt_scale a⟩

theorem ae_good_pth {a : ℝ} (ha : 0 < a) :
    ∀ᵐ q ∂excM 2 a, GoodPath (MoT.S24N8A.pth a q) := by
  filter_upwards [MoT.S24N8A.exc_pth ha,
    Measure.quasiMeasurePreserving_fst.ae ae_goodTwo] with q hq hb
  rw [← hq]
  exact MoT.SRO3.GoodPath.add_const (MoT.SRO3.hat_good (by norm_num) a hb) q.2

/-- The variance-one excursion equals the scaled disk excursion path. -/
theorem ae_scaled_pth {a : ℝ} (ha : 0 < a) :
    ∀ᵐ q ∂excM 2 (√2 * a),
      (scalePath (MoT.S24N8A.pth (√2 * a) q) : ℝ → ℝ) =
        exc 1 a (q.1, q.2 / √2) := by
  filter_upwards [MoT.S24N8A.exc_pth (mul_pos sqrt_two_pos ha)] with q hq
  funext t
  change MoT.S24N8A.pth (√2 * a) q t / √2 = _
  rw [← hq]
  exact exc_scale a q t

end CriticalFK.P63
