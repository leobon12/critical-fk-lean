import CriticalFK.P1050Outline

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint MoT
open scoped ENNReal Classical
namespace CriticalFK.P1050
open S49 ST3 P719 P890

theorem weightEstimate_of : WeightEstimate := by
  intro R law q contracts C _ f hf
  let g : ℝ≥0∞ → ℝ≥0∞ := fun t => f t.toReal
  have hg : Measurable g := hf.comp ENNReal.measurable_toReal
  have he : ∀ᵐ x ∂S44.duoLaw, g (wholeLen x) = f (total x.1) := by
    filter_upwards [law.lengths] with x hx
    simp only [g, hx.1, ENNReal.toReal_ofReal hx.2.1.le]
  have hz : (∫⁻ x, f (total x.1) * zeroSquares x ∂S44.duoLaw) =
      ∫⁻ x, g (wholeLen x) * zeroSquares x ∂S44.duoLaw :=
    lintegral_congr_ae (he.mono fun _ h => congrArg (fun t => t * _) h.symm)
  have hw : (∫⁻ x, g (wholeLen x) * wholeLen x ^ 2 ∂S44.duoLaw) =
      ∫⁻ l in Ioi (0 : ℝ), f l * ENNReal.ofReal l := by
    rw [← law.whole f hf]
    exact lintegral_congr_ae (he.mono fun _ h => congrArg (fun t => t * _) h)
  rw [hz, lintegral_const_mul (f := fun l : ℝ => f l * ENNReal.ofReal l)
    _ (hf.mul measurable_id.ennreal_ofReal)]
  calc _ ≤ C * (ENNReal.ofReal (1-q) *
      ∫⁻ x, g (wholeLen x) * wholeLen x ^ 2 ∂S44.duoLaw) :=
        mul_le_mul' le_rfl (contracts.2 g hg)
    _ = _ := by rw [hw]; ac_rfl

theorem detectEstimate_of : DetectEstimate := by
  intro B D hB htest
  have hi : ∀ᵐ l ∂volume.restrict (Ioi (0 : ℝ)),
      ENNReal.ofReal l⁻¹ * B l ≤ D * ENNReal.ofReal l := by
    have hm : Measurable (fun l : ℝ => ENNReal.ofReal l⁻¹) := by fun_prop
    apply ae_le_of_forall_setLIntegral_le_of_sigmaFinite₀
      (show AEMeasurable (fun l : ℝ => ENNReal.ofReal l⁻¹ * B l) _ from
        hm.aemeasurable.mul hB)
    intro s hs _
    have h := htest (s.indicator (fun _ => 1)) (measurable_const.indicator hs)
    have he (F G : ℝ → ℝ≥0∞) :
        (fun l => F l * (s.indicator (fun _ => 1) l * G l)) =
          s.indicator (fun l => F l * G l) := by
      funext l
      by_cases hl : l ∈ s <;> simp [hl]
    rw [he (fun l => ENNReal.ofReal l⁻¹) B, he (fun _ => D) ENNReal.ofReal] at h
    simpa only [lintegral_indicator hs] using h
  filter_upwards [hi, ae_restrict_mem measurableSet_Ioi] with l hl hpos
  have hcancel : ENNReal.ofReal l * ENNReal.ofReal l⁻¹ = 1 := by
    rw [← ENNReal.ofReal_mul hpos.le, mul_inv_cancel₀ hpos.ne', ENNReal.ofReal_one]
  calc B l = ENNReal.ofReal l * (ENNReal.ofReal l⁻¹ * B l) := by
        rw [← mul_assoc, hcancel, one_mul]
    _ ≤ ENNReal.ofReal l * (D * ENNReal.ofReal l) := mul_le_mul' le_rfl hl
    _ = D * ENNReal.ofReal (l ^ 2) := by
      rw [ENNReal.ofReal_pow hpos.le, pow_two]
      ac_rfl

end CriticalFK.P1050
#print axioms CriticalFK.P1050.weightEstimate_of
#print axioms CriticalFK.P1050.detectEstimate_of
