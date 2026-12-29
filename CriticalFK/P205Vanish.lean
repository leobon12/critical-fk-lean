import CriticalFK.P205Partition
import IGBlueprint.Lib.N80_1GreenDisk

/-! P205: a bounded harmonic function on a collar of the circle whose angular traces vanish
tends to zero at the circle. -/
noncomputable section
open MeasureTheory Set Filter Topology Metric InnerProductSpace IGBlueprint CriticalFK.S10
open scoped ContDiff
namespace CriticalFK.P205

theorem harmonic_log {w : ℂ} (hw : w ≠ 0) : HarmonicAt (fun w : ℂ => Real.log ‖w‖) w :=
  AnalyticAt.harmonicAt_log_norm (f := fun w : ℂ => w) analyticAt_id hw

theorem annulus_bound {ρ₁ C : ℝ} (h0 : 0 < ρ₁) (h1 : ρ₁ < 1) {G : ℂ → ℝ}
    (hG : HarmonicOnNhd G {w | ρ₁ ≤ ‖w‖ ∧ ‖w‖ ≤ 1}) (hC : ∀ w, ρ₁ ≤ ‖w‖ → ‖w‖ ≤ 1 → |G w| ≤ C)
    {z : ℂ} (hz : ρ₁ < ‖z‖) (hz' : ‖z‖ < 1) :
    |G z - pois G z| ≤ 2 * C * (Real.log ‖z‖ / Real.log ρ₁) := by
  have hl : Real.log ρ₁ < 0 := Real.log_neg h0 h1
  have hD : Data G := fun w hw => by
    have h2 : ‖w‖ = 1 := mem_sphere_zero_iff_norm.1 hw
    exact (hG w ⟨by rw [h2]; exact h1.le, h2.le⟩).1.continuousAt.continuousWithinAt
  have hP : ∀ w ∈ ball (0:ℂ) 1, |pois G w| ≤ C := fun w hw => pois_bound hD (fun ζ hζ => by
    have h2 : ‖ζ‖ = 1 := mem_sphere_zero_iff_norm.1 hζ
    exact hC ζ (by rw [h2]; exact h1.le) h2.le) hw
  set O : Set ℂ := {w | ρ₁ < ‖w‖ ∧ ‖w‖ < 1} with hO
  have hOo : IsOpen O := (isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_norm continuous_const)
  have hOb : O ⊆ ball (0:ℂ) 1 := fun w hw => mem_ball_zero_iff.2 hw.2
  have hOc : closure O ⊆ {w | ρ₁ ≤ ‖w‖ ∧ ‖w‖ ≤ 1} :=
    closure_minimal (fun w hw => ⟨hw.1.le, hw.2.le⟩)
      ((isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_norm continuous_const))
  have key : ∀ σ : ℝ, |σ| = 1 → σ * (G z - pois G z) ≤ 2 * C * (Real.log ‖z‖ / Real.log ρ₁) := by
    intro σ hσ
    have h2 := harmonic_le_zero_of_frontier hOo (isBounded_ball.subset hOb)
      (f := fun w => σ * (G w - pois G w) - 2 * C / Real.log ρ₁ * Real.log ‖w‖) ?_ ?_ z ⟨hz, hz'⟩
    · have h3 : 2 * C / Real.log ρ₁ * Real.log ‖z‖ = 2 * C * (Real.log ‖z‖ / Real.log ρ₁) := by ring
      linarith
    · intro w hw
      have hw0 : w ≠ 0 := norm_pos_iff.1 (h0.trans hw.1)
      have h3 := ((hG w ⟨hw.1.le, hw.2.le⟩).sub (pois_harmonic hD w (hOb hw))).const_smul (c := σ)
      have h4 := (harmonic_log hw0).const_smul (c := 2 * C / Real.log ρ₁)
      exact h3.sub h4
    · intro ζ hζ hζ' e he
      have h3 := hOc hζ
      have hζ0 : ζ ≠ 0 := norm_pos_iff.1 (h0.trans_le h3.1)
      have hlog : Tendsto (fun w : ℂ => Real.log ‖w‖) (𝓝[O] ζ) (𝓝 (Real.log ‖ζ‖)) :=
        ((continuous_norm.continuousAt.log (norm_ne_zero_iff.2 hζ0)).tendsto).mono_left
          nhdsWithin_le_nhds
      rcases lt_or_eq_of_le h3.2 with h4 | h4
      · have h5 : ‖ζ‖ = ρ₁ := le_antisymm (not_lt.1 fun h => hζ' ⟨h, h4⟩) h3.1
        rw [h5] at hlog
        have h6 := hlog.const_mul (2 * C / Real.log ρ₁)
        rw [div_mul_cancel₀ _ hl.ne] at h6
        filter_upwards [h6.eventually_const_lt (show 2 * C - e < 2 * C by linarith),
          self_mem_nhdsWithin] with w hw hwO
        have h7 : |σ * (G w - pois G w)| ≤ 2 * C := by
          rw [abs_mul, hσ, one_mul]
          have := abs_sub (G w) (pois G w)
          have := hC w hwO.1.le hwO.2.le
          have := hP w (hOb hwO)
          linarith
        have := le_abs_self (σ * (G w - pois G w))
        linarith
      · have hζs : ζ ∈ sphere (0:ℂ) 1 := mem_sphere_zero_iff_norm.2 h4
        rw [h4, Real.log_one] at hlog
        have h5 : Tendsto G (𝓝[O] ζ) (𝓝 (G ζ)) :=
          (hG ζ h3).1.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        have h6 := (pois_tendsto hD hζs).mono_left (nhdsWithin_mono _ hOb)
        have h7 := ((h5.sub h6).const_mul σ).sub (hlog.const_mul (2 * C / Real.log ρ₁))
        rw [sub_self, mul_zero, mul_zero, sub_zero] at h7
        exact h7.eventually_lt_const he
  rw [abs_le]
  constructor
  · have := key (-1) (by simp); linarith
  · have := key 1 (by simp); linarith

theorem slab_integrable (n : ℕ) {ψ : ℝ → ℝ} (hψ : AngularTest ψ) {F : ℂ → ℝ} {ρ C : ℝ}
    (hn : 2 * sleeveWidth n < 1 - ρ) (hF : ContinuousOn F {w | ρ < ‖w‖ ∧ ‖w‖ < 1})
    (hC : ∀ w, ρ < ‖w‖ → ‖w‖ < 1 → |F w| ≤ C) :
    Integrable fun p : ℝ × ℝ => prof p.1 * ψ p.2 * F (spot n p) := by
  refine ((weight_integrable hψ).abs.mul_const C).mono' (slab_measurable n hψ hn hF)
    (Eventually.of_forall fun p => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  by_cases hp : p.1 ∈ Ioo (0:ℝ) 1
  · have := spot_mem n hn hp
    exact mul_le_mul_of_nonneg_left (hC _ this.1 this.2) (abs_nonneg _)
  · simp [prof_zero hp]

theorem spot_scale (n : ℕ) (s t : ℝ) :
    spot n (s, t) = ((1 - sleeveWidth n * (1 + s) : ℝ) : ℂ) * cis t := rfl

/-- **Vanishing traces, at one point.** -/
theorem vanish_at {ρ C : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ < 1) {F : ℂ → ℝ}
    (hF : HarmonicOnNhd F {w | ρ < ‖w‖ ∧ ‖w‖ < 1}) (hC : ∀ w, ρ < ‖w‖ → ‖w‖ < 1 → |F w| ≤ C)
    (ht : ∀ θ : ℝ, ∀ ψ : ℝ → ℝ, AngularTest ψ →
      Tendsto (fun n => ∫ w, sleeveDensity n ψ w * F (cis θ * w)) atTop (𝓝 0))
    {ρ₁ : ℝ} (hρ : ρ < ρ₁) (hρ1 : ρ₁ < 1) {z : ℂ} (hz : ρ₁ < ‖z‖) (hz' : ‖z‖ < 1) :
    |F z| ≤ 2 * C * (Real.log ‖z‖ / Real.log ρ₁) := by
  have hρ₁ : 0 < ρ₁ := h0.trans_lt hρ
  have hFc : ContinuousOn F {w | ρ < ‖w‖ ∧ ‖w‖ < 1} := fun w hw =>
    (hF w hw).1.continuousAt.continuousWithinAt
  set F' : ℂ → ℝ := fun w => F (-w) with hF'
  have hFc' : ContinuousOn F' {w | ρ < ‖w‖ ∧ ‖w‖ < 1} :=
    hFc.comp continuous_neg.continuousOn fun w hw => by simpa using hw
  have hC' : ∀ w, ρ < ‖w‖ → ‖w‖ < 1 → |F' w| ≤ C := fun w h2 h3 =>
    hC _ (by rwa [norm_neg]) (by rwa [norm_neg])
  set r : ℕ → ℝ → ℝ := fun n s => 1 - sleeveWidth n * (1 + s) with hr
  set L := 2 * C * (Real.log ‖z‖ / Real.log ρ₁) with hL
  set a : ℕ → ℝ := fun n => ∫ s, prof s * F ((r n s : ℂ) * z) with ha
  set b : ℕ → ℝ := fun n => ∫ s, prof s * pois (fun w => F ((r n s : ℂ) * w)) z with hb
  have hzt1 := half1_test hz'
  have hzt2 := half2_test hz'
  have hrat : ρ / ρ₁ < 1 := (div_lt_one hρ₁).2 hρ
  have hev := (width_eventually h1).and (width_eventually hrat)
  -- the scaled points stay in the collar
  have hin : ∀ n, 2 * sleeveWidth n < 1 - ρ / ρ₁ → ∀ s ∈ Ioo (0:ℝ) 1, ∀ w : ℂ, ρ₁ ≤ ‖w‖ → ‖w‖ ≤ 1 →
      ρ < ‖(r n s : ℂ) * w‖ ∧ ‖(r n s : ℂ) * w‖ < 1 := by
    intro n hn s hs w hw1 hw2
    have hw := width_pos n
    have h2 : ρ / ρ₁ < r n s := by simp only [hr]; nlinarith [hs.1, hs.2]
    have h3 : r n s < 1 := by simp only [hr]; nlinarith [hs.1]
    have h4 : 0 < r n s := (div_nonneg h0 hρ₁.le).trans_lt h2
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h4.le]
    refine ⟨?_, by nlinarith⟩
    rw [div_lt_iff₀ hρ₁] at h2
    nlinarith
  have hrc : ∀ n, Continuous fun s : ℝ => ((r n s : ℝ) : ℂ) * z := fun n => by
    simp only [hr]; fun_prop
  have hameas : ∀ n, 2 * sleeveWidth n < 1 - ρ / ρ₁ →
      AEStronglyMeasurable (fun s => prof s * F ((r n s : ℂ) * z)) := by
    intro n hn
    have h2 : (fun s => prof s * F ((r n s : ℂ) * z)) =
        (Ioo (0:ℝ) 1).indicator fun s => prof s * F ((r n s : ℂ) * z) := by
      funext s
      by_cases hs : s ∈ Ioo (0:ℝ) 1
      · rw [indicator_of_mem hs]
      · rw [indicator_of_notMem hs, prof_zero hs, zero_mul]
    rw [h2, aestronglyMeasurable_indicator_iff measurableSet_Ioo]
    exact (prof_continuous.continuousOn.mul (hFc.comp (hrc n).continuousOn fun s hs =>
      hin n hn s hs z hz.le hz'.le)).aestronglyMeasurable measurableSet_Ioo
  have habd : ∀ n, 2 * sleeveWidth n < 1 - ρ / ρ₁ → ∀ s,
      ‖prof s * F ((r n s : ℂ) * z)‖ ≤ prof s * C := by
    intro n hn s
    by_cases hs : s ∈ Ioo (0:ℝ) 1
    · have := hin n hn s hs z hz.le hz'.le
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (prof_nonneg s)]
      exact mul_le_mul_of_nonneg_left (hC _ this.1 this.2) (prof_nonneg s)
    · simp [prof_zero hs]
  have halim : Tendsto a atTop (𝓝 (F z)) := by
    have h2 : F z = ∫ s, prof s * F z := by rw [integral_mul_const, prof_integral, one_mul]
    rw [h2]
    refine tendsto_integral_filter_of_dominated_convergence (fun s => prof s * C) ?_ ?_
      (prof_integrable.mul_const C) (Eventually.of_forall fun s => ?_)
    · filter_upwards [hev] with n hn using hameas n hn.2
    · filter_upwards [hev] with n hn using Eventually.of_forall (habd n hn.2)
    · have h3 : Tendsto (fun n => ((r n s : ℝ) : ℂ) * z) atTop (𝓝 z) := by
        have h4 : Tendsto (fun n => r n s) atTop (𝓝 1) := by
          simpa using (width_tendsto.mul_const (1 + s)).const_sub 1
        have h5 := (Complex.continuous_ofReal.tendsto 1).comp h4
        simpa using h5.mul_const z
      exact ((hF z ⟨hρ.trans hz, hz'⟩).1.continuousAt.tendsto.comp h3).const_mul _
  -- the Poisson part
  have hform : ∀ n, 2 * sleeveWidth n < 1 - ρ ∧ 2 * sleeveWidth n < 1 - ρ / ρ₁ →
      ∀ s, prof s * pois (fun w => F ((r n s : ℂ) * w)) z = (2 * Real.pi)⁻¹ *
        ((∫ t, prof s * half1 z t * F (spot n (s, t))) +
          ∫ t, prof s * half2 z t * F' (spot n (s, t))) := by
    intro n hn s
    by_cases hs : s ∈ Ioo (0:ℝ) 1
    · have hD : Data fun w => F ((r n s : ℂ) * w) := by
        refine hFc.comp (by fun_prop) fun w hw => ?_
        have h2 : ‖w‖ = 1 := mem_sphere_zero_iff_norm.1 hw
        exact hin n hn.2 s hs w (by rw [h2]; exact hρ1.le) h2.le
      rw [pois_split hD hz']
      simp only [mul_assoc (prof s)]
      rw [integral_const_mul, integral_const_mul]
      have h3 : ∀ t, F ((r n s : ℂ) * -cis t) = F' (spot n (s, t)) := fun t => by
        simp only [hF', spot_scale, hr, mul_neg]
      simp only [h3]
      have h4 : ∀ t, F ((r n s : ℂ) * cis t) = F (spot n (s, t)) := fun t => rfl
      simp only [h4]
      ring
    · simp [prof_zero hs]
  have hint1 : ∀ n, 2 * sleeveWidth n < 1 - ρ →
      Integrable fun p : ℝ × ℝ => prof p.1 * half1 z p.2 * F (spot n p) := fun n hn =>
    slab_integrable n hzt1 hn hFc hC
  have hint2 : ∀ n, 2 * sleeveWidth n < 1 - ρ →
      Integrable fun p : ℝ × ℝ => prof p.1 * half2 z p.2 * F' (spot n p) := fun n hn =>
    slab_integrable n hzt2 hn hFc' hC'
  have hblim : Tendsto b atTop (𝓝 0) := by
    have h2 := ht 0 _ hzt1
    have h3 := ht Real.pi _ hzt2
    have e0 : cis 0 = 1 := by simp [cis]
    have eπ : cis Real.pi = -1 := by simp [cis]
    simp only [e0, one_mul] at h2
    simp only [eπ, neg_one_mul] at h3
    have h4 := (h2.add h3).const_mul (2 * Real.pi)⁻¹
    rw [add_zero, mul_zero] at h4
    refine h4.congr' ?_
    filter_upwards [hev] with n hn
    rw [sleeve_polar n hzt1 F, sleeve_polar n hzt2 F']
    have h5 := integral_prod _ (hint1 n hn.1)
    have h6 := integral_prod _ (hint2 n hn.1)
    simp only [hb]
    simp only [hform n hn]
    rw [integral_const_mul, integral_add (hint1 n hn.1).integral_prod_left
      (hint2 n hn.1).integral_prod_left]
    exact congrArg _ (congrArg₂ _ h5 h6)
  have hdiff : ∀ᶠ n in atTop, |a n - b n| ≤ L := by
    filter_upwards [hev] with n hn
    have h2 : Integrable fun s => prof s * F ((r n s : ℂ) * z) :=
      (prof_integrable.mul_const C).mono' (hameas n hn.2) (Eventually.of_forall (habd n hn.2))
    have h3 : Integrable fun s => prof s * pois (fun w => F ((r n s : ℂ) * w)) z := by
      simp only [hform n hn]
      exact ((hint1 n hn.1).integral_prod_left.add (hint2 n hn.1).integral_prod_left).const_mul _
    simp only [ha, hb]
    rw [← integral_sub h2 h3, ← Real.norm_eq_abs]
    have h4 : ∫ s, prof s * L = L := by rw [integral_mul_const, prof_integral, one_mul]
    rw [← h4]
    refine norm_integral_le_of_norm_le (prof_integrable.mul_const L) (Eventually.of_forall fun s => ?_)
    by_cases hs : s ∈ Ioo (0:ℝ) 1
    · rw [← mul_sub, Real.norm_eq_abs, abs_mul, abs_of_nonneg (prof_nonneg s)]
      refine mul_le_mul_of_nonneg_left ?_ (prof_nonneg s)
      refine annulus_bound hρ₁ hρ1 (G := fun w => F ((r n s : ℂ) * w)) (fun w hw => ?_)
        (fun w h5 h6 => ?_) hz hz'
      · have h5 := hin n hn.2 s hs w hw.1 hw.2
        exact Lib.N80GreenDisk.harmonicAt_comp (u := F) (T := fun w => (r n s : ℂ) * w) (hF _ h5)
          (analyticAt_const.mul analyticAt_id)
      · have h7 := hin n hn.2 s hs w h5 h6
        exact hC _ h7.1 h7.2
    · simp [prof_zero hs]
  have h2 := (halim.sub hblim).abs
  rw [sub_zero] at h2
  exact le_of_tendsto h2 hdiff

/-- **A bounded harmonic function whose angular traces vanish tends to zero at the circle.** -/
theorem vanish {ρ C : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ < 1) {F : ℂ → ℝ}
    (hF : HarmonicOnNhd F {w | ρ < ‖w‖ ∧ ‖w‖ < 1}) (hC : ∀ w, ρ < ‖w‖ → ‖w‖ < 1 → |F w| ≤ C)
    (ht : ∀ θ : ℝ, ∀ ψ : ℝ → ℝ, AngularTest ψ →
      Tendsto (fun n => ∫ w, sleeveDensity n ψ w * F (cis θ * w)) atTop (𝓝 0))
    {e : ℝ} (he : 0 < e) : ∃ r < 1, ∀ w, r < ‖w‖ → ‖w‖ < 1 → |F w| < e := by
  set ρ₁ := (1 + ρ) / 2 with hρ₁
  have h2 : ρ < ρ₁ := by rw [hρ₁]; linarith
  have h3 : ρ₁ < 1 := by rw [hρ₁]; linarith
  have h4 : 0 < ρ₁ := h0.trans_lt h2
  have hlim : Tendsto (fun x : ℝ => 2 * C * (Real.log x / Real.log ρ₁)) (𝓝[<] 1) (𝓝 0) := by
    have h5 : Tendsto Real.log (𝓝[<] 1) (𝓝 0) := by
      have := (Real.continuousAt_log one_ne_zero).tendsto
      rw [Real.log_one] at this
      exact this.mono_left nhdsWithin_le_nhds
    simpa using (h5.div_const (Real.log ρ₁)).const_mul (2 * C)
  have h6 := hlim.eventually_lt_const he
  obtain ⟨r, hr, hr'⟩ := (mem_nhdsLT_iff_exists_Ioo_subset).1 h6
  refine ⟨max r ρ₁, max_lt hr h3, fun w hw hw' => ?_⟩
  exact (vanish_at h0 h1 hF hC ht h2 h3 ((le_max_right _ _).trans_lt hw) hw').trans_lt
    (hr' ⟨(le_max_left _ _).trans_lt hw, hw'⟩)

end CriticalFK.P205
