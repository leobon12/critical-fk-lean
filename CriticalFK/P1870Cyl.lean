import CriticalFK.P1870Law

/-! P1870: the shift formula for the field with three marks on the cylinder. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1870
open S01 P35 MoT.S03S2 P54 P1433

/-- The average over the places of the ring, written so that it is measurable in the field. -/
def jr (Φ : CylinderField × ℂ → ℝ≥0∞) (k : CylinderField) : ℝ≥0∞ :=
  (1 + chaosOf k ring) * ∫⁻ u, Φ (k, u) ∂cut ring measurableSet_ring k

theorem measurable_jr {Φ : CylinderField × ℂ → ℝ≥0∞} (hΦ : Measurable Φ) : Measurable (jr Φ) :=
  measurable_place measurableSet_ring hΦ

theorem jr_eq (Φ : CylinderField × ℂ → ℝ≥0∞) {k : CylinderField} (hk : chaosOf k univ ≠ ∞) :
    jr Φ k = ∫⁻ u in ring, Φ (k, u) ∂chaosOf k :=
  cut_int measurableSet_ring ((measure_mono (subset_univ _)).trans_lt hk.lt_top).ne fun u => Φ (k, u)

/-- The place of the ring under all dilations. -/
theorem ring_line {z : ℂ} (hz : z ≠ 0) : ∫⁻ s : ℝ, ring.indicator (1 : ℂ → ℝ≥0∞) ((Real.exp s : ℂ)⁻¹ * z) = 1 := by
  have e : ∀ s : ℝ, ring.indicator (1 : ℂ → ℝ≥0∞) ((Real.exp s : ℂ)⁻¹ * z) =
      (Ioc (Real.log ‖z‖ - 1) (Real.log ‖z‖)).indicator (1 : ℝ → ℝ≥0∞) s := by
    intro s
    have hs : (Real.exp s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.exp_ne_zero _)
    have hl : Real.log ‖(Real.exp s : ℂ)⁻¹ * z‖ = Real.log ‖z‖ - s := by
      rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos s).le,
        Real.log_mul (inv_ne_zero (Real.exp_ne_zero _)) (norm_ne_zero_iff.2 hz), Real.log_inv, Real.log_exp]
      ring
    have h : (Real.exp s : ℂ)⁻¹ * z ∈ ring ↔ s ∈ Ioc (Real.log ‖z‖ - 1) (Real.log ‖z‖) := by
      unfold ring
      rw [mem_ofPred_eq, hl, mem_Ioc]
      constructor
      · rintro ⟨h1, h2, -⟩; exact ⟨by linarith, by linarith⟩
      · rintro ⟨h1, h2⟩; exact ⟨by linarith, by linarith, mul_ne_zero (inv_ne_zero hs) hz⟩
    by_cases hm : (Real.exp s : ℂ)⁻¹ * z ∈ ring
    · rw [indicator_of_mem hm, indicator_of_mem (h.1 hm)]; rfl
    · rw [indicator_of_notMem hm, indicator_of_notMem (mt h.2 hm)]
  simp only [e]
  rw [lintegral_indicator_one measurableSet_Ioc, Real.volume_Ioc, show Real.log ‖z‖ - (Real.log ‖z‖ - 1) = 1 by ring,
    ENNReal.ofReal_one]

/-- The sample seen from a point z of its normalized area, with height c. -/
def seenAt (ω : ShapeSample) (c : ℝ) (z : ℂ) : CylinderField := shift (normalizedSampleField (ω, z)) c

theorem measurable_seenAt : Measurable fun p : (ShapeSample × ℂ) × ℝ => seenAt p.1.1 p.2 p.1.2 := measurable_marked

theorem mul_rescaled {s : ℝ} {z : ℂ} (hz : z ≠ 0) (ω : ShapeSample) (c : ℝ) :
    mulField (rescaled (Real.exp s : ℂ) (ω, c), (Real.exp s : ℂ)⁻¹ * z) = seenAt ω c z := by
  have hs : (Real.exp s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.exp_ne_zero _)
  change mulField (shift (mulField (criticalCylinderField ω, _)) c, _) = shift (mulField (_, z)) c
  rw [P1433.mul_shift _ _ (mul_ne_zero (inv_ne_zero hs) hz), mul_mul _ hs (mul_ne_zero (inv_ne_zero hs) hz),
    mul_inv_cancel_left₀ hs]

/-- One dilation. -/
theorem jr_rescaled {H : CylinderField → ℝ≥0∞} (hH : Measurable H) {ω : ShapeSample} (hω : GoodShape ω)
    (hz : ∀ᵐ z ∂normalizedCylinderArea ω, z ≠ 0) (c s : ℝ) :
    jr (fun p => H (mulField p)) (rescaled (Real.exp s : ℂ) (ω, c)) =
      ENNReal.ofReal (Real.exp (2 * c)) *
        ∫⁻ z, ring.indicator (1 : ℂ → ℝ≥0∞) ((Real.exp s : ℂ)⁻¹ * z) * H (seenAt ω c z) ∂normalizedCylinderArea ω := by
  have hs : (Real.exp s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.exp_ne_zero _)
  rw [jr_eq _ (good_rescaled hω hs c).2.1, ← lintegral_indicator measurableSet_ring, chaos_rescaled hω hs c,
    lintegral_smul_measure, smul_eq_mul]
  congr 1
  have m0 : Measurable fun u : ℂ => H (mulField (rescaled (Real.exp s : ℂ) (ω, c), u)) :=
    hH.comp (measurable_mulField.comp measurable_prodMk_left)
  rw [lintegral_map (m0.indicator measurableSet_ring) (by fun_prop)]
  refine lintegral_congr_ae (hz.mono fun z z0 => ?_)
  change ring.indicator (fun u => H (mulField (rescaled (Real.exp s : ℂ) (ω, c), u))) ((Real.exp s : ℂ)⁻¹ * z) =
    ring.indicator (1 : ℂ → ℝ≥0∞) ((Real.exp s : ℂ)⁻¹ * z) * H (seenAt ω c z)
  by_cases hm : (Real.exp s : ℂ)⁻¹ * z ∈ ring
  · rw [indicator_of_mem hm, indicator_of_mem hm, mul_rescaled z0]; exact (one_mul _).symm
  · rw [indicator_of_notMem hm, indicator_of_notMem hm, zero_mul]

/-- The ring integrated over the dilations. -/
theorem ring_average (μ : Measure ℂ) [SFinite μ] (hz : ∀ᵐ z ∂μ, z ≠ 0) {g : ℂ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ s : ℝ, (∫⁻ z, ring.indicator (1 : ℂ → ℝ≥0∞) ((Real.exp s : ℂ)⁻¹ * z) * g z ∂μ) = ∫⁻ z, g z ∂μ := by
  have m1 : Measurable fun q : ℝ × ℂ => ring.indicator (1 : ℂ → ℝ≥0∞) ((Real.exp q.1 : ℂ)⁻¹ * q.2) * g q.2 := by
    have h : Measurable fun q : ℝ × ℂ => (Real.exp q.1 : ℂ)⁻¹ * q.2 := by fun_prop
    exact ((measurable_one.indicator measurableSet_ring).comp h).mul (hg.comp measurable_snd)
  rw [lintegral_lintegral_swap m1.aemeasurable]
  refine lintegral_congr_ae (hz.mono fun z z0 => ?_)
  have m2 : Measurable fun s : ℝ => ring.indicator (1 : ℂ → ℝ≥0∞) ((Real.exp s : ℂ)⁻¹ * z) := by
    have h : Measurable fun s : ℝ => (Real.exp s : ℂ)⁻¹ * z := by fun_prop
    exact (measurable_one.indicator measurableSet_ring).comp h
  change ∫⁻ s : ℝ, ring.indicator (1 : ℂ → ℝ≥0∞) ((Real.exp s : ℂ)⁻¹ * z) * g z = _
  rw [lintegral_mul_const _ m2, ring_line z0, one_mul]

theorem measurable_seen (ω : ShapeSample) : Measurable fun q : ℂ × ℝ => seenAt ω q.2 q.1 := by
  have h1 : Measurable fun q : ℂ × ℝ => normalizedSampleField (ω, q.1) :=
    (measurable_normalizedSampleField.comp measurable_prodMk_left).comp measurable_fst
  exact P1433.measurable_shift2 h1 measurable_snd

/-- All dilations. -/
theorem jr_line {H : CylinderField → ℝ≥0∞} (hH : Measurable H) {ω : ShapeSample} (hω : GoodShape ω)
    (hz : ∀ᵐ z ∂normalizedCylinderArea ω, z ≠ 0) (c : ℝ) :
    ∫⁻ s : ℝ, jr (fun p => H (mulField p)) (rescaled (Real.exp s : ℂ) (ω, c)) =
      ENNReal.ofReal (Real.exp (2 * c)) * ∫⁻ z, H (seenAt ω c z) ∂normalizedCylinderArea ω := by
  have hp := hω.2.2
  have m0 : Measurable fun z : ℂ => H (seenAt ω c z) := hH.comp ((measurable_seen ω).comp measurable_prodMk_right)
  rw [← ring_average _ hz m0, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact lintegral_congr fun s => jr_rescaled hH hω hz c s

theorem sample_int {F : ShapeSample × ℂ → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ p, F p ∂planeSampleLaw = ∫⁻ ω, (∫⁻ z, F (ω, z) ∂normalizedCylinderArea ω) ∂shapeLaw := by
  rw [planeSampleLaw, Measure.lintegral_bind measurable_planeSampleKernel.aemeasurable hF.aemeasurable]
  exact lintegral_congr fun ω => lintegral_map hF measurable_prodMk_left

/-- The height e^{2c} dc. -/
def heights : Measure ℝ := (volume : Measure ℝ).withDensity fun c => ENNReal.ofReal (Real.exp (2 * c))
theorem measurable_dens : Measurable fun c : ℝ => ENNReal.ofReal (Real.exp (2 * c)) := by fun_prop
instance : SFinite heights := by unfold heights; infer_instance

theorem heights_int {α : Type*} [MeasurableSpace α] (μ : Measure α) [SFinite μ] {F : α × ℝ → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ z, (∫⁻ c, F (z, c) ∂heights) ∂μ = ∫⁻ c : ℝ, ENNReal.ofReal (Real.exp (2 * c)) * ∫⁻ z, F (z, c) ∂μ := by
  have md : Measurable fun c : ℝ => ∫⁻ z, F (z, c) ∂μ := hF.lintegral_prod_left'
  have m : AEMeasurable (Function.uncurry fun z c => F (z, c)) (μ.prod heights) := hF.aemeasurable
  rw [lintegral_lintegral_swap m]
  exact lintegral_withDensity_eq_lintegral_mul _ measurable_dens md

theorem sample_heights {F : (ShapeSample × ℂ) × ℝ → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ q, F q ∂planeSampleLaw.prod heights =
      ∫⁻ ω, (∫⁻ c : ℝ, ENNReal.ofReal (Real.exp (2 * c)) * ∫⁻ z, F ((ω, z), c) ∂normalizedCylinderArea ω) ∂shapeLaw := by
  have mI : Measurable fun p : ShapeSample × ℂ => ∫⁻ c, F (p, c) ∂heights := hF.lintegral_prod_right'
  rw [lintegral_prod _ hF.aemeasurable, sample_int mI]
  refine lintegral_congr fun ω => ?_
  have hs : IsFiniteMeasure (normalizedCylinderArea ω) := ⟨(P51.normalizedCylinderArea_le_one ω).trans_lt ENNReal.one_lt_top⟩
  have m : Measurable fun q : ℂ × ℝ => F ((ω, q.1), q.2) :=
    hF.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
  exact heights_int _ m

theorem area_off : ∀ᵐ ω ∂shapeLaw, ∀ᵐ z ∂normalizedCylinderArea ω, z ≠ 0 :=
  (normalizedCylinderArea_good_of P266.limit_law.1 l22).mono fun _ h => measure_eq_zero_iff_ae_notMem.1 (h.2.1 0)

/-- **The place moved to 1.** -/
theorem ring_free {H : CylinderField → ℝ≥0∞} (hH : Measurable H) :
    ∫⁻ k, jr (fun p => H (mulField p)) k ∂free =
      ∫⁻ q, H (seenAt q.1.1 q.2 q.1.2) ∂planeSampleLaw.prod heights := by
  have mJ : Measurable (jr fun p => H (mulField p)) := measurable_jr (hH.comp measurable_mulField)
  have mS : Measurable fun q : (ShapeSample × ℂ) × ℝ => H (seenAt q.1.1 q.2 q.1.2) := hH.comp measurable_seenAt
  rw [free_rescaled mJ, sample_heights mS]
  refine lintegral_congr_ae ((good_shape.and area_off).mono fun ω h => ?_)
  exact lintegral_congr fun c => jr_line hH h.1 h.2 c

end CriticalFK.P1870
