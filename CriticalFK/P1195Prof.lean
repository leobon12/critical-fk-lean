import CriticalFK.P1195Flat
import CriticalFK.P1194Mobius

/-! P1195: profiles in the depth (distance to the circle in the scale `sleeveWidth k`) and
the position. One profile serves all scales; a change of chart changes only the profile. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory Metric IGBlueprint
open scoped Classical ContDiff ENNReal
namespace CriticalFK.P1195
open S10 P205 P1194

/-- A profile: continuous, with compact support at positive depth. -/
structure Shape (H : ℝ × ℂ → ℝ) : Prop where
  cont : Continuous H
  comp : HasCompactSupport H
  pos : ∀ x ∈ tsupport H, 0 < x.1

/-- The profile at the scale `k`, as a function on the disk. -/
def pr (H : ℝ × ℂ → ℝ) (k : ℕ) (z : ℂ) : ℝ := (sleeveWidth k)⁻¹ * H (depth k z, z)

/-- Averages of `u` against all profiles tend to zero. -/
def ProfZero (u : ℂ → ℝ) : Prop := ∀ H, Shape H →
  Tendsto (fun k => ∫ z in ball (0 : ℂ) 1, pr H k z * u z) atTop (𝓝 0)

theorem Shape.bounds {H : ℝ × ℂ → ℝ} (h : Shape H) : ∃ a b M : ℝ, 0 < a ∧ 0 < b ∧ 0 < M ∧
    (∀ x, H x ≠ 0 → a ≤ x.1 ∧ x.1 ≤ b) ∧ ∀ x, |H x| ≤ M := by
  obtain ⟨M, hM⟩ := h.comp.exists_bound_of_continuous h.cont
  rcases (tsupport H).eq_empty_or_nonempty with he | hne
  · refine ⟨1, 1, |M| + 1, one_pos, one_pos, by positivity, fun x hx => ?_, fun x => ?_⟩
    · exact absurd (subset_tsupport H hx) (by rw [he]; exact notMem_empty x)
    · have := hM x; rw [Real.norm_eq_abs] at this; linarith [le_abs_self M]
  · obtain ⟨p, hp, hpm⟩ := h.comp.isCompact.exists_isMinOn hne continuous_fst.continuousOn
    obtain ⟨q, hq, hqm⟩ := h.comp.isCompact.exists_isMaxOn hne continuous_fst.continuousOn
    refine ⟨p.1, q.1, |M| + 1, h.pos p hp, h.pos q hq, by positivity, fun x hx => ?_, fun x => ?_⟩
    · exact ⟨hpm (subset_tsupport H hx), hqm (subset_tsupport H hx)⟩
    · have := hM x; rw [Real.norm_eq_abs] at this; linarith [le_abs_self M]

/-- Late profiles live close to the circle. -/
theorem deep {b r : ℝ} (hr : r < 1) :
    ∀ᶠ k in atTop, ∀ z : ℂ, depth k z ≤ b → r < ‖z‖ := by
  have h0 : Tendsto (fun k => |b| * sleeveWidth k) atTop (𝓝 0) := by
    simpa using width_tendsto.const_mul |b|
  have h1 : 0 < 1 - (max r 0) ^ 2 := by
    have h2 : max r 0 < 1 := max_lt hr one_pos
    nlinarith [le_max_right r 0]
  filter_upwards [h0.eventually_lt_const h1] with k hk z hz
  by_contra hn
  have h3 : ‖z‖ ≤ max r 0 := (not_lt.1 hn).trans (le_max_left _ _)
  have h4 : ‖z‖ ^ 2 ≤ (max r 0) ^ 2 := pow_le_pow_left₀ (norm_nonneg z) h3 2
  have h5 := (div_le_iff₀ (width_pos k)).1 hz
  have h6 := mul_le_mul_of_nonneg_right (le_abs_self b) (width_pos k).le
  linarith

theorem rim_meas {Θ : Set ℝ} (hΘ : MeasurableSet Θ) (c : ℝ) :
    MeasurableSet {z : ℂ | 1 - ‖z‖ ^ 2 ≤ c ∧ ‖z‖ < 1 ∧ z.arg ∈ Θ} := by
  have h1 : MeasurableSet {z : ℂ | 1 - ‖z‖ ^ 2 ≤ c} :=
    (isClosed_le (continuous_const.sub (continuous_norm.pow 2)) continuous_const).measurableSet
  have h2 : MeasurableSet {z : ℂ | ‖z‖ < 1} := (isOpen_lt continuous_norm continuous_const).measurableSet
  exact h1.inter (h2.inter (Complex.measurable_arg hΘ))

/-- The area of a thin collar over a set of angles. -/
theorem rim_area {Θ : Set ℝ} (hΘ : MeasurableSet Θ) {c : ℝ} (h0 : 0 ≤ c) (hc : c ≤ 1) :
    volume {z : ℂ | 1 - ‖z‖ ^ 2 ≤ c ∧ ‖z‖ < 1 ∧ z.arg ∈ Θ} ≤ ENNReal.ofReal c * volume Θ := by
  set R : Set ℂ := {z : ℂ | 1 - ‖z‖ ^ 2 ≤ c ∧ ‖z‖ < 1 ∧ z.arg ∈ Θ} with hR
  have hRm : MeasurableSet R := rim_meas hΘ _
  rw [← lintegral_indicator_one hRm, ← Complex.lintegral_comp_polarCoord_symm]
  have hI : MeasurableSet (Icc (1 - c) 1 : Set ℝ) := measurableSet_Icc
  calc ∫⁻ p in polarCoord.target, ENNReal.ofReal p.1 • R.indicator 1 (Complex.polarCoord.symm p)
      ≤ ∫⁻ p in polarCoord.target, ((Icc (1 - c) 1 ×ˢ Θ : Set (ℝ × ℝ)).indicator 1 p : ℝ≥0∞) := by
        refine setLIntegral_mono_ae' polarCoord.open_target.measurableSet (ae_of_all _ fun p hp => ?_)
        have hp1 : 0 < p.1 := hp.1
        by_cases h : Complex.polarCoord.symm p ∈ R
        · have hn : ‖Complex.polarCoord.symm p‖ = p.1 := by
            rw [Complex.norm_polarCoord_symm, abs_of_pos hp1]
          have ha : (Complex.polarCoord.symm p).arg = p.2 := by
            rw [Complex.polarCoord_symm_apply, Complex.ofReal_cos, Complex.ofReal_sin,
              Complex.arg_mul_cos_add_sin_mul_I hp1 ⟨hp.2.1, hp.2.2.le⟩]
          have h' := h
          obtain ⟨h1, h2, h3⟩ := h
          rw [hn] at h1 h2
          rw [ha] at h3
          have hm : p ∈ (Icc (1 - c) 1 ×ˢ Θ : Set (ℝ × ℝ)) :=
            ⟨⟨by nlinarith, h2.le⟩, h3⟩
          rw [indicator_of_mem hm, indicator_of_mem h']
          simp only [Pi.one_apply, smul_eq_mul, mul_one]
          exact ENNReal.ofReal_le_one.2 h2.le
        · rw [indicator_of_notMem h, smul_zero]; exact zero_le
    _ ≤ ∫⁻ p, ((Icc (1 - c) 1 ×ˢ Θ : Set (ℝ × ℝ)).indicator 1 p : ℝ≥0∞) := setLIntegral_le_lintegral _ _
    _ = ENNReal.ofReal c * volume Θ := by
        rw [lintegral_indicator_one (hI.prod hΘ), Measure.volume_eq_prod, Measure.prod_prod,
          Real.volume_Icc, sub_sub_cancel]

/-- The integral of a bounded function which lives in a thin collar over some angles. -/
theorem rim_bound {Θ : Set ℝ} (hΘ : MeasurableSet Θ) (hΘ' : Θ ⊆ Icc (-Real.pi) Real.pi) {b K : ℝ}
    (hb : 0 < b) (hK : 0 ≤ K) : ∀ᶠ k in atTop, ∀ F : ℂ → ℝ,
      (∀ z ∈ ball (0 : ℂ) 1, |F z| ≤ K) →
      (∀ z ∈ ball (0 : ℂ) 1, F z ≠ 0 → depth k z ≤ b ∧ z.arg ∈ Θ) →
      |∫ z in ball (0 : ℂ) 1, (sleeveWidth k)⁻¹ * F z| ≤ K * b * (volume Θ).toReal := by
  have h0 : Tendsto (fun k => b * sleeveWidth k) atTop (𝓝 0) := by
    simpa using width_tendsto.const_mul b
  filter_upwards [h0.eventually_lt_const one_pos] with k hk F hF hs
  have hw := width_pos k
  set R : Set ℂ := {z : ℂ | 1 - ‖z‖ ^ 2 ≤ b * sleeveWidth k ∧ ‖z‖ < 1 ∧ z.arg ∈ Θ} with hR
  have hRm : MeasurableSet R := rim_meas hΘ _
  have hRD : R ⊆ ball 0 1 := fun z hz => mem_ball_zero_iff.2 hz.2.1
  have hΘf : volume Θ ≠ ⊤ := ((measure_mono hΘ').trans_lt measure_Icc_lt_top).ne
  have ha := rim_area hΘ (c := b * sleeveWidth k) (by positivity) hk.le
  have haf : volume R ≠ ⊤ := (ha.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hΘf.lt_top)).ne
  have e : ∫ z in ball (0 : ℂ) 1, (sleeveWidth k)⁻¹ * F z = ∫ z in R, (sleeveWidth k)⁻¹ * F z :=
    (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_ball hRD fun z hz => by
      by_contra hne
      have h1 := hs z hz.1 fun h => hne (by rw [h, mul_zero])
      exact hz.2 ⟨(div_le_iff₀ hw).1 h1.1, mem_ball_zero_iff.1 hz.1, h1.2⟩)
  rw [e]
  have h1 : ‖∫ z in R, (sleeveWidth k)⁻¹ * F z‖ ≤ ((sleeveWidth k)⁻¹ * K) * volume.real R := by
    refine norm_setIntegral_le_of_norm_le_const haf.lt_top fun z hz => ?_
    rw [norm_mul, norm_inv, Real.norm_eq_abs, abs_of_pos hw]
    exact mul_le_mul_of_nonneg_left (hF z (hRD hz)) (inv_nonneg.2 hw.le)
  have h2 : volume.real R ≤ b * sleeveWidth k * (volume Θ).toReal := by
    have := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hΘf) ha
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at this
  rw [Real.norm_eq_abs] at h1
  refine h1.trans ((mul_le_mul_of_nonneg_left h2 (by positivity)).trans (le_of_eq ?_))
  field_simp

/-- All angles. -/
theorem rim_total {b K : ℝ} (hb : 0 < b) (hK : 0 ≤ K) : ∀ᶠ k in atTop, ∀ F : ℂ → ℝ,
      (∀ z ∈ ball (0 : ℂ) 1, |F z| ≤ K) → (∀ z ∈ ball (0 : ℂ) 1, F z ≠ 0 → depth k z ≤ b) →
      |∫ z in ball (0 : ℂ) 1, (sleeveWidth k)⁻¹ * F z| ≤ K * b * (2 * Real.pi) := by
  filter_upwards [rim_bound (Θ := Icc (-Real.pi) Real.pi) measurableSet_Icc Subset.rfl hb hK]
    with k hk F h1 h2
  have h := hk F h1 fun z hz h => ⟨h2 z hz h, (Complex.neg_pi_lt_arg z).le, Complex.arg_le_pi z⟩
  rwa [Real.volume_Icc, ENNReal.toReal_ofReal (by linarith [Real.pi_pos]),
    show Real.pi - -Real.pi = 2 * Real.pi by ring] at h

theorem pr_cont {H : ℝ × ℂ → ℝ} (h : Continuous H) (k : ℕ) : Continuous (pr H k) :=
  continuous_const.mul (h.comp ((depth_smooth k).continuous.prodMk continuous_id))

/-- Bounded functions are integrable against a profile if they are measurable in a collar. -/
theorem pr_integrable {H : ℝ × ℂ → ℝ} (h : Shape H) {u : ℂ → ℝ} {K r : ℝ} (hr : r < 1)
    (hu : AEStronglyMeasurable u (volume.restrict {z : ℂ | r < ‖z‖ ∧ ‖z‖ < 1}))
    (hK : ∀ z, |u z| ≤ K) : ∀ᶠ k in atTop,
      IntegrableOn (fun z => pr H k z * u z) (ball (0 : ℂ) 1) := by
  obtain ⟨a, b, M, -, -, hM, hs, hb⟩ := h.bounds
  filter_upwards [deep (b := b) hr] with k hk
  have hA : MeasurableSet {z : ℂ | r < ‖z‖ ∧ ‖z‖ < 1} :=
    (measurableSet_lt measurable_const continuous_norm.measurable).inter
      (measurableSet_lt continuous_norm.measurable measurable_const)
  have hAf : volume {z : ℂ | r < ‖z‖ ∧ ‖z‖ < 1} < ⊤ :=
    (measure_mono fun z hz => mem_ball_zero_iff.2 hz.2).trans_lt measure_ball_lt_top
  have h1 : IntegrableOn (fun z => pr H k z * u z) {z : ℂ | r < ‖z‖ ∧ ‖z‖ < 1} := by
    have : IsFiniteMeasure (volume.restrict {z : ℂ | r < ‖z‖ ∧ ‖z‖ < 1}) :=
      isFiniteMeasure_restrict.2 hAf.ne
    refine Integrable.of_bound (C := (sleeveWidth k)⁻¹ * M * K)
      ((pr_cont h.cont k).aestronglyMeasurable.mul hu) (ae_of_all _ fun z => ?_)
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, pr, abs_mul, abs_of_pos (inv_pos.2 (width_pos k))]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hb _) (inv_nonneg.2 (width_pos k).le)) (hK z)
      (abs_nonneg _) (mul_nonneg (inv_nonneg.2 (width_pos k).le) hM.le)
  refine h1.of_forall_sdiff_eq_zero measurableSet_ball fun z hz => ?_
  by_contra hne
  have h2 : H (depth k z, z) ≠ 0 := fun h => hne (by rw [pr, h, mul_zero, zero_mul])
  exact hz.2 ⟨hk z (hs _ h2).2, mem_ball_zero_iff.1 hz.1⟩

/-- **The sleeve is a profile.** -/
theorem sleeve_shape (θ : ℝ) {ψ : ℝ → ℝ} (hψ : AngularTest ψ) :
    ∃ H : ℝ × ℂ → ℝ, Shape H ∧ ContDiff ℝ ∞ H ∧ ∀ (k : ℕ) (z : ℂ), ‖z‖ < 1 →
      sleeveDensity k ψ (cis (-θ) * z) = pr H k z := by
  obtain ⟨L, G, h1, h2, h3, h4, h5⟩ := exists_profile (l := cis (-θ)) (a := 0) (cis_norm _) (by simp) hψ
  have hs := side_pos L
  let e : ℝ × ℂ → (Fin 3 → ℝ) := fun x => ![x.1 / side L, x.2.re / side L, x.2.im / side L]
  have he : ContDiff ℝ ∞ e := by
    refine contDiff_pi.2 fun i => ?_
    fin_cases i
    · exact contDiff_fst.div_const _
    · exact (Complex.reCLM.contDiff.comp contDiff_snd).div_const _
    · exact (Complex.imCLM.contDiff.comp contDiff_snd).div_const _
  let e' : (Fin 3 → ℝ) → ℝ × ℂ := fun x => (side L * x 0, ⟨side L * x 1, side L * x 2⟩)
  have hee (x : ℝ × ℂ) : e' (e x) = x := by
    refine Prod.ext ?_ (Complex.ext ?_ ?_)
    · exact mul_div_cancel₀ _ hs.ne'
    · exact mul_div_cancel₀ _ hs.ne'
    · exact mul_div_cancel₀ _ hs.ne'
  have he'c : Continuous e' := by
    refine (by fun_prop : Continuous fun x : Fin 3 → ℝ => side L * x 0).prodMk ?_
    have : (fun x : Fin 3 → ℝ => (⟨side L * x 1, side L * x 2⟩ : ℂ)) =
        fun x => ((side L * x 1 : ℝ) : ℂ) + ((side L * x 2 : ℝ) : ℂ) * Complex.I := by
      funext x; exact (Complex.mk_eq_add_mul_I _ _)
    rw [this]; fun_prop
  have hsupp : tsupport (G ∘ e) ⊆ e' '' tsupport G := by
    refine closure_minimal (fun x hx => ⟨e x, subset_tsupport G hx, hee x⟩) (h2.isCompact.image he'c).isClosed
  have hL : (0 : ℝ) < ((L : ℝ) + 1)⁻¹ := by positivity
  refine ⟨G ∘ e, ⟨(h1.comp he).continuous, (h2.isCompact.image he'c).of_isClosed_subset
    (isClosed_tsupport _) hsupp, fun x hx => ?_⟩, h1.comp he, fun k z hz => ?_⟩
  · have hcl : IsClosed {y : Fin 3 → ℝ | ((L : ℝ) + 1)⁻¹ ≤ side L * y 0} :=
      isClosed_le continuous_const (by fun_prop)
    obtain ⟨y, hy, rfl⟩ := hsupp hx
    exact hL.trans_le (closure_minimal (fun y hy => (h4 y hy).1) hcl hy)
  · have h6 := h5 k z hz
    have hm : ∀ y : ℂ, IGBlueprint.Lib.N36_3.diskMob 0 y = y := fun y => by
      simp [IGBlueprint.Lib.N36_3.diskMob]
    simp only [hm] at h6
    rw [deriv_const_mul_field, deriv_id'', mul_one, cis_norm, one_pow, mul_one] at h6
    exact h6

end CriticalFK.P1195
