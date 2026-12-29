import CriticalFK.P93CoarseMass

/-! **The coarse tilt estimate of Lemma 4.2**: `S04.U4_2_coarse_tilt`. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc MoT.Sk03
open MoT.S03A9A
open LQGMetric (circleAvg)
open scoped NNReal ENNReal Classical

namespace CriticalFK.P93

theorem measurable_semi (t x : ℝ) : Measurable fun h => S04.semicircleAverage h t x :=
  (Lib.N76_1Readings.measurable_quantumCircle (⊤ : Window)).comp
    (show Measurable (fun h : PlaneField => (h, (x : ℂ), Real.exp (-t))) from
      measurable_id.prodMk (measurable_const.prodMk measurable_const))

theorem semi_fold (t x : ℝ) : ∀ᵐ h ∂W,
    S04.semicircleAverage (P95.fold h) t x = obs x (Real.exp (-t)) h :=
  P40.ae_planeCircleGood.mono fun _ H => P95.average_fold H t x

/-- The tilted pinned law, realized on the whole-plane field. -/
theorem tilt_eq (lam t x : ℝ) :
    S04.gaussianTilt lam t x = (tiltW x (Real.exp (-t)) lam).map P95.fold := by
  have hv : S04.averageVariance t x = ∫ h, obs x (Real.exp (-t)) h ^ 2 ∂W := by
    unfold S04.averageVariance
    rw [P95.pinnedLaw_eq, integral_map P95.measurable_fold.aemeasurable
      ((measurable_semi t x).pow_const 2).aestronglyMeasurable]
    exact integral_congr_ae ((semi_fold t x).mono fun h e => by simp only [e])
  have hf : Measurable fun h => ENNReal.ofReal
      (Real.exp (lam * S04.semicircleAverage h t x - lam ^ 2 * S04.averageVariance t x / 2)) :=
    (((measurable_semi t x).const_mul lam).sub_const _).exp.ennreal_ofReal
  unfold S04.gaussianTilt
  rw [P95.pinnedLaw_eq]
  ext s hs
  rw [withDensity_apply _ hs, setLIntegral_map hs hf P95.measurable_fold,
    Measure.map_apply P95.measurable_fold hs, tiltW, S03F4.tilt,
    withDensity_apply _ (P95.measurable_fold hs)]
  refine lintegral_congr_ae (ae_restrict_of_ae ((semi_fold t x).mono fun h e => ?_))
  simp only [e, S03F4.dens, hv, mul_pow, integral_const_mul]

/-- **The coarse tilt estimate.** -/
theorem U4_2_coarse_tilt_of (hC : CriticalFK.S04.U4_2_local_chaos) :
    CriticalFK.S04.U4_2_coarse_tilt := by
  intro q Λ d D hq _ hd hdD
  obtain ⟨γ₁, hγ₁, C, hCt, hb⟩ := coarse_bound hC (Λ := Λ) hq hd (hd.trans hdD).le
  obtain ⟨γ₀, hγ₀, hle⟩ := exists_start hγ₁.2
  refine ⟨γ₀, hγ₀, C, hCt, fun γ hγ t ht x hx a b hda _ hbD hab lam hlam => ?_⟩
  have hρ := Real.exp_pos (-t)
  have := tiltW_prob x hρ lam
  rw [tilt_eq]
  refine ⟨inferInstance, ?_⟩
  refine (lintegral_map_le _ P95.measurable_fold.aemeasurable).trans ?_
  refine le_trans (lintegral_mono_ae ?_) (hb γ ⟨hle.trans_lt hγ.1, hγ.2⟩ (Real.exp (-t)) x lam a b hρ
    (Real.exp_le_one_iff.2 (by linarith)) (abs_le.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩) hlam
    (hd.trans_le hda) hbD hab)
  filter_upwards [(tiltW_ac x _ lam).ae_le (semi_fold t x)] with h e
  refine le_of_eq (congrArg (· ^ (-q)) ?_)
  unfold S04.coarseMass
  rw [e, div_eq_mul_inv, mul_comm, ← ENNReal.ofReal_inv_of_pos (Real.exp_pos _), ← Real.exp_neg]
  unfold fac half
  rw [Real.log_exp, mul_comm a, mul_comm b]
  congr 4
  ring

end CriticalFK.P93
