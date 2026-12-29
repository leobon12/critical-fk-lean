import CriticalFK.P335Traffic
import CriticalFK.P335Chart
import CriticalFK.P335Parallelogram

/-! P335: the unit flow obtained by sweeping parallel segments through a chart. -/

noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal
namespace CriticalFK.P335
open CriticalFK.S15 CriticalFK.P30

theorem sweep_integral {S T : Set ℂ} (c : ConfChart volume volume S T)
    (p u v : ℂ) (hd : crs u v ≠ 0)
    (hS : S ⊆ (fun z : ℂ => p + (z.re • u + z.im • v)) ''
      (Icc (0 : ℝ) 1 ×ℂ Icc (0 : ℝ) 1))
    (η : ℝ → Curve ℂ)
    (hη : ∀ s ∈ Ioo (0 : ℝ) 1, c.Corr (seg (p + s • u) v) (η s))
    {F : ℂ → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ s in Icc (0 : ℝ) 1, lineIntegral F (η s)) =
      ∫⁻ y, F y * chartDensity c (‖v‖ₑ / ENNReal.ofReal |crs u v|) y := by
  let G : ℂ → ℝ≥0∞ := S.indicator fun x => F (c.g x) * c.lam x
  have hG : Measurable G := ((hF.comp c.hg).mul c.hlam).indicator c.hS
  have hv : v ≠ 0 := by rintro rfl; simp [crs] at hd
  have ha : ENNReal.ofReal |crs u v| ≠ 0 := by
    exact ne_of_gt (ENNReal.ofReal_pos.2 (abs_pos.2 hd))
  have hid := lintegral_parallelogram_eq p u v hd G hG
  rw [show (∫⁻ z in ((fun z : ℂ => p + (z.re • u + z.im • v)) ''
      (Icc (0 : ℝ) 1 ×ℂ Icc (0 : ℝ) 1)), G z) =
      ∫⁻ x in S, F (c.g x) * c.lam x from by
        dsimp only [G]
        rw [lintegral_indicator c.hS, Measure.restrict_restrict c.hS,
          inter_eq_left.mpr hS]] at hid
  rw [chartDensity_integral c _ hF, ← hid]
  calc (∫⁻ s in Icc (0 : ℝ) 1, lineIntegral F (η s)) =
      ∫⁻ s in Icc (0 : ℝ) 1, ‖v‖ₑ * ∫⁻ t in Icc (0 : ℝ) 1,
        G (p + s • u + t • v) := by
        apply lintegral_congr_ae
        have hae : ∀ᵐ s ∂volume.restrict (Icc (0 : ℝ) 1), s ∈ Ioo (0 : ℝ) 1 := by
          rw [Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
          exact ae_restrict_mem measurableSet_Ioo
        filter_upwards [hae] with s hs
        rw [c.lineIntegral_eq (hη s hs) hF, lineIntegral_seg _ hv hG]
    _ = ‖v‖ₑ * ∫⁻ s in Icc (0 : ℝ) 1, ∫⁻ t in Icc (0 : ℝ) 1,
        G (p + s • u + t • v) := by
        apply lintegral_const_mul
        exact Measurable.lintegral_prod_right' (f := fun q : ℝ × ℝ =>
          G (p + q.1 • u + q.2 • v)) (hG.comp (by fun_prop))
    _ = _ := by
      rw [div_eq_mul_inv, ← mul_assoc, mul_assoc ‖v‖ₑ,
        ENNReal.inv_mul_cancel ha ENNReal.ofReal_ne_top, mul_one]

theorem sweep_flow {S T : Set ℂ} (c : ConfChart volume volume S T)
    (p u v : ℂ) (hd : crs u v ≠ 0)
    (hS : S ⊆ (fun z : ℂ => p + (z.re • u + z.im • v)) ''
      (Icc (0 : ℝ) 1 ×ℂ Icc (0 : ℝ) 1))
    (η : ℝ → Curve ℂ) (hmη : Measurable η)
    (hη : ∀ s ∈ Ioo (0 : ℝ) 1, c.Corr (seg (p + s • u) v) (η s))
    (hvS : volume S < ∞) (hvT : volume T < ∞) :
    IsTrafficDensity volume ((volume.restrict (Icc (0 : ℝ) 1)).map η)
      (chartDensity c (‖v‖ₑ / ENNReal.ofReal |crs u v|)) := by
  let k := ‖v‖ₑ / ENNReal.ofReal |crs u v|
  have hk : k < ∞ := ENNReal.div_lt_top (by simp) (by
    exact ne_of_gt (ENNReal.ofReal_pos.2 (abs_pos.2 hd)))
  apply trafficDensity_of_averages _ _ hmη _ _ (measurable_chartDensity c k)
  · apply lintegral_lt_top_of_energy (measurable_chartDensity c k) c.hT hvT
    · intro x hx; simp [chartDensity, hx]
    · rw [energy_chartDensity]
      exact ENNReal.mul_lt_top (ENNReal.pow_lt_top hk) hvS
  · exact fun F hF => sweep_integral c p u v hd hS η hη hF

end CriticalFK.P335
