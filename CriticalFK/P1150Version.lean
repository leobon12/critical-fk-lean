import CriticalFK.P1150Mean

/-! If characters of small records come arbitrarily close, then the mean of
the large record has, on the success event, a version for the small one. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1150

theorem limUnder_meas {Ω : Type} [MeasurableSpace Ω] {f : ℕ → Ω → ℂ}
    (hf : ∀ n, StronglyMeasurable (f n)) :
    StronglyMeasurable fun ω => limUnder atTop fun n => f n ω := StronglyMeasurable.limUnder hf

variable {Ω : Type} {𝒢 𝒜 : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P]

theorem version_of_ae_limit (h𝒜 : 𝒜 ≤ mΩ) {f : ℕ → Ω → ℂ} {g : Ω → ℂ}
    (hf : ∀ n, StronglyMeasurable[𝒜] (f n))
    (h : ∀ᵐ ω ∂P, Tendsto (fun n => f n ω) atTop (𝓝 (g ω))) :
    ∃ g', StronglyMeasurable[𝒜] g' ∧ g =ᵐ[P] g' := by
  refine ⟨fun ω => limUnder atTop fun n => f n ω,
    @limUnder_meas Ω 𝒜 f hf, ?_⟩
  filter_upwards [h] with ω hω
  exact hω.limUnder_eq.symm

theorem cis_version (h𝒢 : 𝒢 ≤ mΩ) (h𝒜 : 𝒜 ≤ 𝒢) {G : Set Ω} (hG : MeasurableSet[𝒜] G)
    {X b : Ω → ℝ} (hX : Measurable X) (hb : Measurable[𝒢] b) {s : ℝ}
    (h2 : ∀ E, MeasurableSet[𝒢] E → E ⊆ G →
      ∫ ω in E, cis (X ω) ∂P = ∫ ω in E, charGaussian (b ω) s ∂P)
    (hseq : ∀ ε > 0, ∃ (𝒜' : MeasurableSpace Ω) (a : Ω → ℝ) (s' : ℝ), 𝒜' ≤ 𝒜 ∧
      MeasurableSet[𝒜'] G ∧ Measurable[𝒜'] a ∧ s' ≤ s + ε ∧
      ∀ E, MeasurableSet[𝒜'] E → E ⊆ G →
        ∫ ω in E, cis (X ω) ∂P = ∫ ω in E, charGaussian (a ω) s' ∂P) :
    ∃ g', StronglyMeasurable[𝒜] g' ∧ G.indicator (fun ω => cis (b ω)) =ᵐ[P] g' := by
  choose 𝒜' a s' h1 h3 h4 h5 h6 using fun n : ℕ => hseq (1 / ((n : ℝ) + 1)) Nat.one_div_pos_of_nat
  have hGm := h𝒢 _ (h𝒜 _ hG)
  have hbm : Measurable b := hb.mono h𝒢 le_rfl
  have ham : ∀ n, Measurable (a n) := fun n => (h4 n).mono ((h1 n).trans (h𝒜.trans h𝒢)) le_rfl
  let f : ℕ → Ω → ℂ := fun n => G.indicator fun ω => cis (a n ω)
  let g : Ω → ℂ := G.indicator fun ω => cis (b ω)
  have hfs : ∀ n, StronglyMeasurable[𝒜] (f n) := fun n =>
    ((continuous_cis'.measurable.comp ((h4 n).mono (h1 n) le_rfl)).stronglyMeasurable).indicator hG
  have hgm : StronglyMeasurable g :=
    ((continuous_cis'.measurable.comp hbm).stronglyMeasurable).indicator hGm
  have hfm : ∀ n, StronglyMeasurable (f n) := fun n => (hfs n).mono (h𝒜.trans h𝒢)
  have hbd : ∀ n ω, ‖(f n - g) ω‖ ≤ 2 := by
    intro n ω
    by_cases hω : ω ∈ G
    · simp only [f, g, Pi.sub_apply, indicator_of_mem hω]
      exact (norm_sub_le _ _).trans (by rw [norm_cis, norm_cis]; norm_num)
    · simp [f, g, indicator_of_notMem hω]
  have hL : ∀ n, MemLp (f n - g) 2 P := fun n =>
    MemLp.of_bound ((hfm n).sub hgm).aestronglyMeasurable 2 (ae_of_all _ (hbd n))
  have hI : ∀ n, ∫ ω, ‖(f n - g) ω‖ ^ 2 ∂P ≤ 1 / ((n : ℝ) + 1) := by
    intro n
    have hs : ∫ ω, ‖(f n - g) ω‖ ^ 2 ∂P = ∫ ω in G, ‖cis (b ω) - cis (a n ω)‖ ^ 2 ∂P := by
      rw [← integral_indicator hGm]
      refine integral_congr_ae (ae_of_all _ fun ω => ?_)
      by_cases hω : ω ∈ G
      · simp only [f, g, Pi.sub_apply, indicator_of_mem hω]
        rw [norm_sub_rev]
      · simp [f, g, indicator_of_notMem hω]
    rw [hs, close_means h𝒢 ((h1 n).trans h𝒜) (h3 n) hX (h4 n) hb (h6 n) h2]
    have hp : P.real G ≤ 1 := measureReal_le_one
    have hp0 : 0 ≤ P.real G := measureReal_nonneg
    have hd : s' n - s ≤ 1 / ((n : ℝ) + 1) := by linarith [h5 n]
    have he := Real.add_one_le_exp (-(s' n - s) / 2)
    have hq : (0 : ℝ) < 1 / ((n : ℝ) + 1) := Nat.one_div_pos_of_nat
    have hu : 2 * (1 - Real.exp (-(s' n - s) / 2)) ≤ 1 / ((n : ℝ) + 1) := by linarith
    calc _ ≤ 1 / ((n : ℝ) + 1) * P.real G := mul_le_mul_of_nonneg_right hu hp0
      _ ≤ _ := mul_le_of_le_one_right hq.le hp
  have ht : Tendsto (fun n => eLpNorm (f n - g) 2 P) atTop (𝓝 0) := by
    have he : ∀ n, eLpNorm (f n - g) 2 P ≤ ENNReal.ofReal (√(1 / ((n : ℝ) + 1))) := by
      intro n
      rw [(hL n).eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [Real.sqrt_eq_rpow]
      norm_num
      have := hI n
      simp only [one_div] at this
      exact Real.rpow_le_rpow (integral_nonneg fun _ => by positivity) this (by norm_num)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun _ => zero_le) he
    have hz : Tendsto (fun n : ℕ => √(1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
      have := (Real.continuous_sqrt.tendsto 0).comp (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      rw [Real.sqrt_zero] at this
      exact this
    simpa using ENNReal.tendsto_ofReal hz
  obtain ⟨ns, _, hns⟩ := (tendstoInMeasure_of_tendsto_eLpNorm (by norm_num)
    (fun n => (hfm n).aestronglyMeasurable) hgm.aestronglyMeasurable ht).exists_seq_tendsto_ae
  exact version_of_ae_limit (h𝒜.trans h𝒢) (fun i => hfs (ns i)) hns

theorem tendsto_im_cis (x : ℝ) :
    Tendsto (fun n : ℕ => ((n : ℝ) + 1) * (cis (((n : ℝ) + 1)⁻¹ * x)).im) atTop (𝓝 x) := by
  have h : HasDerivAt (fun t : ℝ => Real.sin (t * x)) x 0 := by
    have := ((hasDerivAt_id (0 : ℝ)).mul_const x).sin
    simpa using this
  have h1 := h.tendsto_slope_zero_right
  have h2 : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => by
      simp only [mem_Ioi]; positivity⟩
    simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  refine (h1.comp h2).congr fun n => ?_
  simp only [Function.comp_apply, inv_inv, zero_add, zero_mul, Real.sin_zero, sub_zero, smul_eq_mul]
  rw [cis, Complex.exp_ofReal_mul_I_im]

/-- Versions of the characters of all multiples give one of the variable. -/
theorem real_version (h𝒜 : 𝒜 ≤ mΩ) {G : Set Ω} {b : Ω → ℝ}
    (h : ∀ n : ℕ, ∃ g', StronglyMeasurable[𝒜] g' ∧
      G.indicator (fun ω => cis (((n : ℝ) + 1)⁻¹ * b ω)) =ᵐ[P] g') :
    ∃ g' : Ω → ℝ, Measurable[𝒜] g' ∧ ∀ᵐ ω ∂P, ω ∈ G → g' ω = b ω := by
  choose g hg he using h
  let f : ℕ → Ω → ℂ := fun n ω => ((((n : ℝ) + 1) * (g n ω).im : ℝ) : ℂ)
  have hf : ∀ n, StronglyMeasurable[𝒜] (f n) := fun n =>
    (Complex.measurable_ofReal.comp
      (measurable_const.mul (Complex.measurable_im.comp (hg n).measurable))).stronglyMeasurable
  let F : Ω → ℂ := G.indicator fun ω => (b ω : ℂ)
  obtain ⟨g', h1, h2⟩ := version_of_ae_limit (P := P) h𝒜 (g := F) hf (by
    filter_upwards [ae_all_iff.2 he] with ω hω
    by_cases hG : ω ∈ G
    · simp only [F, indicator_of_mem hG]
      refine (Complex.continuous_ofReal.tendsto _).comp ?_
      refine (tendsto_im_cis (b ω)).congr fun n => ?_
      rw [← hω n, indicator_of_mem hG]
    · simp only [F, indicator_of_notMem hG]
      refine tendsto_const_nhds.congr fun n => ?_
      simp [f, ← hω n, indicator_of_notMem hG])
  refine ⟨fun ω => (g' ω).re, Complex.measurable_re.comp h1.measurable, ?_⟩
  filter_upwards [h2] with ω hω hG
  rw [← hω]
  simp [F, indicator_of_mem hG]

end CriticalFK.P1150
