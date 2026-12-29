import CriticalFK.P205Bump

/-! P205: integrals against the sleeve densities in polar coordinates, and their limits. -/
noncomputable section
open MeasureTheory Set Filter Topology Metric IGBlueprint CriticalFK.S10
open scoped ContDiff
namespace CriticalFK.P205

/-- The normalized radial profile. -/
def prof (s : ℝ) : ℝ := sleeveBump s / ∫ t, sleeveBump t

theorem prof_nonneg (s : ℝ) : 0 ≤ prof s := div_nonneg (bump_nonneg s) bump_integral_pos.le
theorem prof_integrable : Integrable prof := bump_integrable.div_const _
theorem prof_integral : ∫ s, prof s = 1 := by
  unfold prof; rw [integral_div, div_self bump_integral_pos.ne']
theorem prof_zero {s : ℝ} (h : s ∉ Ioo (0:ℝ) 1) : prof s = 0 := by
  unfold prof; rw [bump_zero h, zero_div]
theorem prof_continuous : Continuous prof := bump_smooth.continuous.div_const _

theorem cis_norm (t : ℝ) : ‖cis t‖ = 1 := Complex.norm_exp_ofReal_mul_I t

theorem cis_continuous : Continuous cis := by unfold cis; fun_prop

/-- The point of the sleeve with the coordinates `(s, t)`. -/
def spot (n : ℕ) (p : ℝ × ℝ) : ℂ := ((1 - sleeveWidth n * (1 + p.1) : ℝ) : ℂ) * cis p.2

theorem spot_norm (n : ℕ) {p : ℝ × ℝ} (h : p.1 ∈ Ioo (0:ℝ) 1) :
    ‖spot n p‖ = 1 - sleeveWidth n * (1 + p.1) := by
  unfold spot
  rw [norm_mul, cis_norm, mul_one, Complex.norm_real, Real.norm_of_nonneg]
  nlinarith [width_le n, width_pos n, h.1, h.2]

theorem spot_continuous (n : ℕ) : Continuous (spot n) := by
  unfold spot
  exact (Complex.continuous_ofReal.comp (by fun_prop)).mul (cis_continuous.comp continuous_snd)

theorem integral_affine {ε : ℝ} (hε : 0 < ε) (g : ℝ × ℝ → ℝ) :
    ∫ p : ℝ × ℝ, ε * g (1 - ε * (1 + p.1), p.2) = ∫ p, g p := by
  let e : ℝ ≃ₜ ℝ := (Homeomorph.mulLeft₀ (-ε) (neg_ne_zero.2 hε.ne')).trans
    (Homeomorph.addLeft (1 - ε))
  have he : ∀ s, e s = 1 - ε * (1 + s) := fun s => by
    show (1 - ε) + -ε * s = _
    ring
  have h1 : (volume : Measure ℝ).map e = ENNReal.ofReal ε⁻¹ • volume := by
    have h2 : (e : ℝ → ℝ) = (fun x => (1 - ε) + x) ∘ (fun x => -ε * x) := by
      funext s
      simp only [Function.comp_apply, he]
      ring
    rw [h2, ← Measure.map_map (measurable_const_add _) (measurable_const_mul _), Real.map_volume_mul_left
      (neg_ne_zero.2 hε.ne'), Measure.map_smul, map_add_left_eq_self]
    · simp [abs_of_pos hε]
    · exact (measurable_const_add _).aemeasurable
  let E : ℝ × ℝ ≃ₜ ℝ × ℝ := e.prodCongr (Homeomorph.refl ℝ)
  have h3 : (volume : Measure (ℝ × ℝ)).map E = ENNReal.ofReal ε⁻¹ • volume := by
    have h4 := Measure.map_prod_map (volume : Measure ℝ) (volume : Measure ℝ)
      e.continuous.measurable (measurable_id (α := ℝ))
    rw [Measure.map_id, h1, Measure.prod_smul_left] at h4
    exact h4.symm
  have h5 := E.measurableEmbedding.integral_map (μ := (volume : Measure (ℝ × ℝ))) g
  rw [h3, integral_smul_measure, ENNReal.toReal_ofReal (inv_pos.2 hε).le, smul_eq_mul] at h5
  have h6 : ∀ p : ℝ × ℝ, E p = (1 - ε * (1 + p.1), p.2) := fun p => Prod.ext (he p.1) rfl
  simp only [h6] at h5
  rw [integral_const_mul, ← h5, ← mul_assoc, mul_inv_cancel₀ hε.ne', one_mul]

/-- **The sleeve integral in polar coordinates**, for any function. -/
theorem sleeve_polar (n : ℕ) {ψ : ℝ → ℝ} (hψ : AngularTest ψ) (F : ℂ → ℝ) :
    ∫ w, sleeveDensity n ψ w * F w = ∫ p : ℝ × ℝ, prof p.1 * ψ p.2 * F (spot n p) := by
  have hε := width_pos n
  set ε := sleeveWidth n with hεd
  set A : ℝ × ℝ → ℝ := fun p => prof ((1 - p.1) / ε - 1) / ε * ψ p.2 * F ((p.1 : ℂ) * cis p.2)
    with hA
  have h1 : ∫ w, sleeveDensity n ψ w * F w = ∫ p, A p := by
    have h0 : ∫ p in polarCoord.target, A p = ∫ p, A p := by
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp => ?_
      rw [polarCoord_target, mem_prod, not_and_or] at hp
      rcases hp with hp | hp
      · have : prof ((1 - p.1) / ε - 1) = 0 := prof_zero fun h => by
          have h2 := h.2
          rw [sub_lt_iff_lt_add, div_lt_iff₀ hε] at h2
          have : p.1 ≤ 0 := not_lt.1 hp
          have := width_le n
          linarith
        simp [hA, this]
      · have : ψ p.2 = 0 := image_eq_zero_of_notMem_tsupport fun h => hp (hψ.2.2 h)
        simp [hA, this]
    rw [← Complex.integral_comp_polarCoord_symm, ← h0]
    · refine setIntegral_congr_fun polarCoord.open_target.measurableSet fun p hp => ?_
      rw [polarCoord_target] at hp
      have hr : 0 < p.1 := hp.1
      have ht : p.2 ∈ Ioo (-Real.pi) Real.pi := hp.2
      have h2 : Complex.polarCoord.symm p = (p.1 : ℂ) * cis p.2 := by
        rw [Complex.polarCoord_symm_apply, cis, Complex.exp_mul_I, Complex.ofReal_cos,
          Complex.ofReal_sin]
      have h3 : ‖(p.1 : ℂ) * cis p.2‖ = p.1 := by
        rw [norm_mul, cis_norm, mul_one, Complex.norm_real, Real.norm_of_nonneg hr.le]
      have h4 : ((p.1 : ℂ) * cis p.2).arg = p.2 := by
        rw [cis, Complex.exp_mul_I]
        exact Complex.arg_mul_cos_add_sin_mul_I hr ⟨ht.1, ht.2.le⟩
      simp only [smul_eq_mul, hA]
      rw [h2]
      unfold sleeveDensity prof
      rw [h3, h4, ← hεd]
      have := bump_integral_pos.ne'
      field_simp
  rw [h1, ← integral_affine hε A]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  simp only [hA]
  rw [show (1 - (1 - ε * (1 + p.1))) / ε - 1 = p.1 by field_simp; ring]
  unfold spot
  rw [← hεd]
  field_simp

theorem weight_integrable {ψ : ℝ → ℝ} (hψ : AngularTest ψ) :
    Integrable fun p : ℝ × ℝ => prof p.1 * ψ p.2 :=
  prof_integrable.mul_prod (hψ.1.continuous.integrable_of_hasCompactSupport hψ.2.1)

theorem spot_mem {ρ : ℝ} (n : ℕ) (hn : 2 * sleeveWidth n < 1 - ρ) {p : ℝ × ℝ}
    (h : p.1 ∈ Ioo (0:ℝ) 1) : spot n p ∈ {w : ℂ | ρ < ‖w‖ ∧ ‖w‖ < 1} := by
  have hw := width_pos n
  simp only [mem_ofPred_eq, spot_norm n h]
  constructor <;> nlinarith [h.1, h.2]

theorem slab_measurable (n : ℕ) {ψ : ℝ → ℝ} (hψ : AngularTest ψ) {F : ℂ → ℝ} {ρ : ℝ}
    (hn : 2 * sleeveWidth n < 1 - ρ) (hF : ContinuousOn F {w | ρ < ‖w‖ ∧ ‖w‖ < 1}) :
    AEStronglyMeasurable (fun p : ℝ × ℝ => prof p.1 * ψ p.2 * F (spot n p)) := by
  set S : Set (ℝ × ℝ) := Prod.fst ⁻¹' Ioo (0:ℝ) 1 with hS
  have hSm : MeasurableSet S := measurable_fst measurableSet_Ioo
  have h1 : (fun p : ℝ × ℝ => prof p.1 * ψ p.2 * F (spot n p)) =
      S.indicator fun p => prof p.1 * ψ p.2 * F (spot n p) := by
    funext p
    by_cases hp : p ∈ S
    · rw [indicator_of_mem hp]
    · rw [indicator_of_notMem hp, prof_zero hp, zero_mul, zero_mul]
  rw [h1, aestronglyMeasurable_indicator_iff hSm]
  refine ContinuousOn.aestronglyMeasurable ?_ hSm
  refine ((prof_continuous.comp continuous_fst).mul
    (hψ.1.continuous.comp continuous_snd)).continuousOn.mul ?_
  exact hF.comp (spot_continuous n).continuousOn fun p hp => spot_mem n hn hp

theorem width_eventually {ρ : ℝ} (hρ : ρ < 1) : ∀ᶠ n in atTop, 2 * sleeveWidth n < 1 - ρ := by
  have := width_tendsto.const_mul 2
  rw [mul_zero] at this
  exact this.eventually_lt_const (by linarith)

/-- **Radial limits give the trace.** -/
theorem tendsto_sleeve {ψ : ℝ → ℝ} (hψ : AngularTest ψ) {F : ℂ → ℝ} {ρ C : ℝ} (hρ : ρ < 1)
    (hF : ContinuousOn F {w | ρ < ‖w‖ ∧ ‖w‖ < 1}) (hC : ∀ w, ρ < ‖w‖ → ‖w‖ < 1 → |F w| ≤ C)
    {v : ℝ → ℝ} (hv : ∀ᵐ t : ℝ, Tendsto (fun r : ℝ => F ((r : ℂ) * cis t)) (𝓝[<] 1) (𝓝 (v t))) :
    Tendsto (fun n => ∫ w, sleeveDensity n ψ w * F w) atTop (𝓝 (∫ t, v t * ψ t)) := by
  simp only [sleeve_polar _ hψ]
  have h1 : ∫ t, v t * ψ t = ∫ p : ℝ × ℝ, prof p.1 * ψ p.2 * v p.2 := by
    have := integral_prod_mul (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ)) prof
      (fun t => v t * ψ t)
    rw [prof_integral, one_mul] at this
    rw [← this]
    exact integral_congr_ae (Eventually.of_forall fun p => by simp only; ring)
  rw [h1]
  refine tendsto_integral_filter_of_dominated_convergence (fun p => |prof p.1 * ψ p.2| * C) ?_ ?_
    ((weight_integrable hψ).abs.mul_const C) ?_
  · filter_upwards [width_eventually hρ] with n hn using slab_measurable n hψ hn hF
  · filter_upwards [width_eventually hρ] with n hn
    refine Eventually.of_forall fun p => ?_
    rw [Real.norm_eq_abs, abs_mul]
    by_cases hp : p.1 ∈ Ioo (0:ℝ) 1
    · have := spot_mem n hn hp
      exact mul_le_mul_of_nonneg_left (hC _ this.1 this.2) (abs_nonneg _)
    · simp [prof_zero hp]
  · have h2 : ∀ᵐ p : ℝ × ℝ, Tendsto (fun r : ℝ => F ((r : ℂ) * cis p.2)) (𝓝[<] 1) (𝓝 (v p.2)) :=
      Measure.quasiMeasurePreserving_snd.ae hv
    filter_upwards [h2] with p hp
    by_cases hs : p.1 ∈ Ioo (0:ℝ) 1
    · refine Tendsto.const_mul _ (hp.comp (f := fun n => 1 - sleeveWidth n * (1 + p.1)) ?_)
      refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => ?_⟩
      · have := (width_tendsto.mul_const (1 + p.1)).const_sub 1
        simpa using this
      · have := width_pos n
        simp only [mem_Iio]
        nlinarith [hs.1]
    · simp [prof_zero hs]

end CriticalFK.P205
