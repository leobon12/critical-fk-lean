import CriticalFK.P225Stage
import IGBlueprint.Lib.CurvePartClock
import IGBlueprint.Lib.N27_5TravelRuns
import IGBlueprint.Lib.N4_5

/-! Equality of directed portions under a continuous strict finite clock. -/
noncomputable section
open Set Topology IGBlueprint
open scoped NNReal ENNReal
namespace CriticalFK.P225

theorem clocked_portion {S : ℝ} (c : FiniteClock S) (a : Stage)
    (ha : a.generated) (hc : Continuous a.η) (hl : a.life = (c.nn S : ℝ≥0∞))
    (f : SphereMap) (hf : ContinuousOn f (closure half))
    (p : Curve) (σ : ℝ)
    (he : ∀ t ∈ Icc 0 S, f (pt (a.η (c.nn t))) = p.run (σ + t))
    {t : ℝ} (ht : t ∈ Icc 0 S) :
    (a.segment (c.nn t)).map f = p.part σ (σ + t) := by
  let F : ℝ → Sph := fun u => pt (a.η (((c.nn t : ℝ) * u).toNNReal))
  have hFc : Continuous F := OnePoint.continuous_coe.comp
    (hc.comp (continuous_real_toNNReal.comp (continuous_const.mul continuous_id)))
  have hFhalf : MapsTo F unitInterval (closure half) := by
    intro u hu
    apply IGBlueprint.Lib.N4_5.pt_mem_closure_half
    apply ha.2.1
    rw [hl]
    have hprod : ((c.nn t : ℝ) * u).toNNReal ≤ c.nn t := by
      apply Real.toNNReal_le_iff_le_coe.mpr
      exact mul_le_of_le_one_right (c.nn t).coe_nonneg hu.2
    exact_mod_cast hprod.trans
      (c.strictMonoOn_nn.monotoneOn ht ⟨c.nonneg, le_rfl⟩ ht.2)
  have hmap : (a.segment (c.nn t)).map f = Curve.ofFun (f ∘ F) :=
    IGBlueprint.Lib.N27_5.map_ofFun_on hFc.continuousOn
      (isCompact_Icc.image hFc)
      (hf.mono (image_subset_iff.mpr hFhalf)) (mapsTo_image _ _)
  rw [hmap]
  have hff : ContinuousOn (f ∘ F) unitInterval := hf.comp hFc.continuousOn hFhalf
  rcases ht.1.eq_or_lt with hzero | hpos
  · subst t
    apply IGBlueprint.Lib.N5_2.ofFun_congr
    intro u _
    simpa [F, Curve.part, c.nn_zero] using he 0 ⟨le_rfl, c.nonneg⟩
  · have hct : 0 < c.toFun t := by
      rw [← c.zero]
      exact c.strict ⟨le_rfl, c.nonneg⟩ ht hpos
    let φ : ℝ → ℝ := fun u => c.toFun (t * u) / c.toFun t
    have hmul : ∀ u ∈ unitInterval, t * u ∈ Icc 0 t := fun u hu =>
      ⟨mul_nonneg ht.1 hu.1, mul_le_of_le_one_right ht.1 hu.2⟩
    have hmulS : MapsTo (fun u => t * u) unitInterval (Icc 0 S) :=
      fun u hu => ⟨(hmul u hu).1, (hmul u hu).2.trans ht.2⟩
    have hφmap : ∀ u ∈ unitInterval, φ u ∈ unitInterval := by
      intro u hu
      refine ⟨div_nonneg (c.nonneg_at (hmulS hu)) hct.le, (div_le_one hct).mpr ?_⟩
      exact c.strict.monotoneOn (hmulS hu) ht (hmul u hu).2
    have hφc : ContinuousOn φ unitInterval :=
      (c.cont.comp (continuous_const.mul continuous_id).continuousOn hmulS).div_const _
    have hφm : MonotoneOn φ unitInterval := by
      intro u hu v hv huv
      exact div_le_div_of_nonneg_right
        (c.strict.monotoneOn (hmulS hu) (hmulS hv)
          (mul_le_mul_of_nonneg_left huv ht.1)) hct.le
    have hφ0 : φ 0 = 0 := by simp [φ, c.zero]
    have hφ1 : φ 1 = 1 := by simp [φ, hct.ne']
    rw [← IGBlueprint.Lib.N5_2.ofFun_comp hff hφmap hφc hφm hφ0 hφ1]
    apply IGBlueprint.Lib.N5_2.ofFun_congr
    intro u hu
    have hclock : (((c.nn t : ℝ) * φ u).toNNReal) = c.nn (t * u) := by
      rw [c.coe_nn ht]
      change (c.toFun t * (c.toFun (t * u) / c.toFun t)).toNNReal = _
      rw [mul_div_cancel₀ _ hct.ne']
      rfl
    change f (pt (a.η (((c.nn t : ℝ) * φ u).toNNReal))) =
      p.run (σ + (σ + t - σ) * u)
    rw [hclock, he _ (hmulS hu)]
    congr 1
    ring

#print axioms clocked_portion
end CriticalFK.P225
