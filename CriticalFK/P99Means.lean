import CriticalFK.P99Below
import CriticalFK.P99Tilt

/-! P99: the identity of the three marks below the critical value, on the sample space, for real tests; the
normalized length as a probability measure on the line, and its image on the circle. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc MoT.Anc6 MoT.For MoT.S33P1
open scoped ENNReal NNReal Classical

namespace CriticalFK.P99
open CriticalFK.S04

variable {γ s : ℝ}

theorem power_pos (hγ : Subcritical γ) : ∀ᵐ ω ∂stripNoiseLaw, perimeterPower γ ω / perimeterMoment γ ≠ 0 := by
  have h := P90.sub_mem hγ
  filter_upwards [P90.perimeter_bead h] with ω hω
  refine ENNReal.div_ne_zero.2 ⟨?_, (P90.moment_pos h).2.ne⟩
  rw [perimeterPower, hω.2]
  exact (ENNReal.rpow_pos (ENNReal.ofReal_pos.2 (div_pos hω.1 (P90.gap_pos h))) ENNReal.ofReal_ne_top).ne'

/-- The tilted law has the same null sets. -/
theorem ac_tilt (hγ : Subcritical γ) : stripNoiseLaw ≪ diskTilt γ :=
  withDensity_absolutelyContinuous' ((P90.measurable_power γ).div_const _).aemeasurable (power_pos hγ)

/-- The disk on the half-plane. -/
def half (γ s : ℝ) (ω : StripNoise) : HField := ofStrip γ (S04.diskField γ s ω)

theorem measurable_half (hγ : Subcritical γ) (s : ℝ) : Measurable (half γ s) :=
  (P91.measurable_ofStrip γ).comp (by rw [P91.diskField_eq hγ.2.ne]; exact P90.measurable_field _ _)

/-- The normalized length. -/
def nlen (γ s : ℝ) (ω : StripNoise) : Measure ℝ := (ENNReal.ofReal s)⁻¹ • halfLength γ (half γ s ω)

/-- What is used of the normalized length. -/
structure Good (γ s : ℝ) (ω : StripNoise) : Prop where
  prob : IsProbabilityMeasure (nlen γ s ω)
  atom : ∀ x, nlen γ s ω {x} = 0
  circ : (nlen γ s ω).map P91.bd = (ENNReal.ofReal s)⁻¹ • ((diskState γ (S04.diskField γ s ω)).2.2 : Measure ℂ)

theorem good_of (hs : 0 < s) {ω : StripNoise} (H : CircleLength ((halfLength γ (half γ s ω)).map P91.bd) s) : Good γ s ω := by
  have hf := P91.CircleLength.finite H
  have h0 : ENNReal.ofReal s ≠ 0 := (ENNReal.ofReal_pos.2 hs).ne'
  refine ⟨⟨?_⟩, fun x => ?_, ?_⟩
  · have := H.2.1
    rw [Measure.map_apply P91.measurable_bd MeasurableSet.univ, preimage_univ] at this
    rw [nlen, Measure.smul_apply, this, smul_eq_mul, ENNReal.inv_mul_cancel h0 ENNReal.ofReal_ne_top]
  · have := H.2.2.1 (P91.bd x)
    rw [Measure.map_apply P91.measurable_bd (measurableSet_singleton _)] at this
    have h1 : halfLength γ (half γ s ω) {x} = 0 := measure_mono_null (fun y hy => by
      rw [mem_singleton_iff] at hy; rw [hy]; exact mem_singleton _) this
    rw [nlen, Measure.smul_apply, h1, smul_zero]
  · rw [nlen, Measure.map_smul _ P91.measurable_bd.aemeasurable, P91.lengthState_eq]
    exact congrArg _ (@P91.finiteVersion_coe _ hf).symm

theorem below_good (hγ : Subcritical γ) (hs : 0 < s) : ∀ᵐ ω ∂stripNoiseLaw, Good γ s ω := by
  have h := P91.below_good hγ hs
  rw [P91.shapeLaw_eq hγ.2.ne] at h
  filter_upwards [(ac_tilt hγ).ae_le h] with ω hω
  exact good_of hs hω

theorem below_ker (hγ : Subcritical γ) (hs : 0 < s) : ∀ᵐ ω ∂stripNoiseLaw,
    nlen γ s ω = (ENNReal.ofReal (P91.rawLen γ s))⁻¹ • lenKer γ (P91.rawLen γ s) (half γ s ω) := by
  have h := (reg_all hγ hs).good
  rw [← P91.half_law hγ, diskHalfLaw, P91.shapeLaw_eq hγ.2.ne] at h
  have h1 := (ac_tilt hγ).ae_le (ae_of_ae_map (measurable_half hγ s).aemeasurable h)
  filter_upwards [h1] with ω hω
  rw [lenKer_apply hω.2.1, nlen, P91.halfLength_eq hγ.2.ne, smul_smul, P91.factor_eq hγ hs]

/-! ## The two means -/

section Means
variable {l : ℝ}

def ones (γ l : ℝ) (Ψ : HField → ℝ≥0∞) (h : HField) : ℝ≥0∞ := (ENNReal.ofReal l)⁻¹ * mean1 γ l Ψ h

def threes (γ l : ℝ) (Ψ : HField → ℝ≥0∞) (h : HField) : ℝ≥0∞ := (ENNReal.ofReal l)⁻¹ * ((ENNReal.ofReal l)⁻¹ ^ 2 *
  ∫⁻ b, ∫⁻ a, ∫⁻ x, fun1 γ Ψ (S24N9B.mv γ h a b) (third a b x) ∂lenKer γ l h ∂lenKer γ l h ∂lenKer γ l h)

theorem measurable_ones {Ψ : HField → ℝ≥0∞} (hΨ : Measurable Ψ) : Measurable (ones γ l Ψ) := (measurable_mean1 hΨ).const_mul _

theorem measurable_threes {Ψ : HField → ℝ≥0∞} (hΨ : Measurable Ψ) : Measurable (threes γ l Ψ) := by
  refine (Measurable.const_mul ?_ _).const_mul _
  have m3 : Measurable fun q : ((HField × ℝ) × ℝ) × ℝ => fun1 γ Ψ (S24N9B.mv γ q.1.1.1 q.1.2 q.1.1.2) (third q.1.2 q.1.1.2 q.2) := by
    refine (measurable_fun1 hΨ).comp (Measurable.prodMk ?_ ?_)
    · exact (S24N9B.measurable_mv γ).comp (measurable_fst.fst.fst.prodMk (measurable_fst.snd.prodMk measurable_fst.fst.snd))
    · exact measurable_third.comp (measurable_fst.fst.snd.prodMk (measurable_fst.snd.prodMk measurable_snd))
  have m2 := Measurable.lintegral_kernel_prod_right' (κ := (lenKer γ l).comap (fun q : (HField × ℝ) × ℝ => q.1.1) measurable_fst.fst) m3
  have m1 := Measurable.lintegral_kernel_prod_right' (κ := (lenKer γ l).comap (fun q : HField × ℝ => q.1) measurable_fst) m2
  exact Measurable.lintegral_kernel_prod_right' (κ := lenKer γ l) m1

theorem means_eq (hγ : Subcritical γ) (hs : 0 < s) {Ψ : HField → ℝ≥0∞} (hΨ : Measurable Ψ) :
    ∫⁻ ω, ones γ (P91.rawLen γ s) Ψ (half γ s ω) ∂diskTilt γ = ∫⁻ ω, threes γ (P91.rawLen γ s) Ψ (half γ s ω) ∂diskTilt γ := by
  have hR : Zip.Range γ := ⟨(Real.sqrt_lt_sqrt (by norm_num) (by norm_num)).trans hγ.1, hγ.2⟩
  have hm := measurable_half hγ s
  have hl := P91.rawLen_pos hγ hs
  have h0 : (ENNReal.ofReal (P91.rawLen γ s))⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 hl).ne'
  have e : (diskTilt γ).map (half γ s) = diskAt γ 2 (P91.rawLen γ s) := by
    rw [← P91.half_law hγ, diskHalfLaw, P91.shapeLaw_eq hγ.2.ne]; rfl
  rw [← lintegral_map (measurable_ones hΨ) hm, ← lintegral_map (measurable_threes hΨ) hm, e]
  unfold ones threes
  rw [lintegral_const_mul' _ _ h0, lintegral_const_mul' _ _ h0]
  exact congrArg _ (three_marks hR hl (reg_all hγ hs) hΨ)

end Means

/-! ## Real tests -/

section Real
variable {c : ℝ → ℝ} {M : ℝ}

theorem fun1_val (φ : HTest) (h : HField) (x : ℝ) :
    fun1 γ (fun H => ENNReal.ofReal (c (H φ))) h x = ENNReal.ofReal (val c φ γ h x) := by
  unfold fun1 val
  split_ifs
  · simp
  · rfl

theorem val_nonneg (hc0 : ∀ x, 0 ≤ c x) (φ : HTest) (h : HField) (x : ℝ) : 0 ≤ val c φ γ h x := by
  unfold val
  split_ifs
  · exact le_rfl
  · exact hc0 _

theorem ones_eq (φ : HTest) {l : ℝ} {h : HField} {N : Measure ℝ} (e : N = (ENNReal.ofReal l)⁻¹ • lenKer γ l h) :
    ones γ l (fun H => ENNReal.ofReal (c (H φ))) h = ∫⁻ x, ENNReal.ofReal (val c φ γ h x) ∂N := by
  rw [e, lintegral_smul_measure]
  simp only [ones, mean1, fun1_val, smul_eq_mul]

theorem threes_eq (hc : Continuous c) (φ : HTest) {l : ℝ} (hl : 0 < l) {h : HField} {N : Measure ℝ} [IsProbabilityMeasure N]
    (e : N = (ENNReal.ofReal l)⁻¹ • lenKer γ l h) :
    threes γ l (fun H => ENNReal.ofReal (c (H φ))) h = ∫⁻ q, ENNReal.ofReal (val3 c φ γ h q) ∂N.prod (N.prod N) := by
  have h0 : (ENNReal.ofReal l)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 hl).ne'
  have m3 : Measurable (val3 c φ γ h) := (measurable_val3 hc φ γ).comp measurable_prodMk_left
  rw [lintegral_prod _ m3.ennreal_ofReal.aemeasurable]
  have e2 : ∀ b, ∫⁻ q : ℝ × ℝ, ENNReal.ofReal (val3 c φ γ h (b, q)) ∂N.prod N =
      ∫⁻ a, ∫⁻ x, ENNReal.ofReal (val3 c φ γ h (b, a, x)) ∂N ∂N := fun b =>
    lintegral_prod _ (m3.comp measurable_prodMk_left).ennreal_ofReal.aemeasurable
  simp only [e2]
  rw [e]
  simp only [lintegral_smul_measure, smul_eq_mul, lintegral_const_mul' _ _ h0]
  unfold threes
  simp only [fun1_val]
  rw [sq, mul_assoc]
  rfl

theorem mean_bound {X : Type} [MeasurableSpace X] {N : Measure X} [IsProbabilityMeasure N] {f : X → ℝ} (hM : ∀ x, |f x| ≤ M) :
    ∫⁻ x, ENNReal.ofReal (f x) ∂N ≤ ENNReal.ofReal M := by
  refine (lintegral_mono fun x => ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (hM x))).trans ?_
  simp

/-- **The identity of the three marks**, below the critical value. -/
theorem below_id (hγ : Subcritical γ) (hs : 0 < s) (hc : Continuous c) (hc0 : ∀ x, 0 ≤ c x) (hM : ∀ x, |c x| ≤ M) (φ : HTest) :
    ∃ A B : StripNoise → ℝ, Measurable A ∧ Measurable B ∧ (∀ ω, |A ω| ≤ M) ∧ (∀ ω, |B ω| ≤ M) ∧
      (∀ᵐ ω ∂stripNoiseLaw, A ω = ∫ x, val c φ γ (half γ s ω) x ∂nlen γ s ω) ∧
      (∀ᵐ ω ∂stripNoiseLaw, B ω = ∫ q, val3 c φ γ (half γ s ω) q ∂(nlen γ s ω).prod ((nlen γ s ω).prod (nlen γ s ω))) ∧
      ∫ ω, A ω ∂diskTilt γ = ∫ ω, B ω ∂diskTilt γ := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have hl := P91.rawLen_pos hγ hs
  let Ψ : HField → ℝ≥0∞ := fun H => ENNReal.ofReal (c (H φ))
  have hΨ : Measurable Ψ := (hc.measurable.comp (LQGMetric.measurable_distOn_apply φ)).ennreal_ofReal
  have hm := measurable_half hγ s
  let A₀ : StripNoise → ℝ≥0∞ := fun ω => ones γ (P91.rawLen γ s) Ψ (half γ s ω)
  let B₀ : StripNoise → ℝ≥0∞ := fun ω => threes γ (P91.rawLen γ s) Ψ (half γ s ω)
  have mA : Measurable A₀ := (measurable_ones hΨ).comp hm
  have mB : Measurable B₀ := (measurable_threes hΨ).comp hm
  have hcut : ∀ X : ℝ≥0∞, |(min X (ENNReal.ofReal M)).toReal| ≤ M := fun X => by
    rw [abs_of_nonneg ENNReal.toReal_nonneg]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (min_le_right _ _)).trans (ENNReal.toReal_ofReal hM0).le
  have bA : ∀ᵐ ω ∂stripNoiseLaw, A₀ ω ≤ ENNReal.ofReal M := by
    filter_upwards [below_ker hγ hs, below_good hγ hs] with ω h2 h3
    have := h3.prob
    exact (ones_eq φ h2).trans_le (mean_bound fun x => val_bound hM φ _ _ x)
  have bB : ∀ᵐ ω ∂stripNoiseLaw, B₀ ω ≤ ENNReal.ofReal M := by
    filter_upwards [below_ker hγ hs, below_good hγ hs] with ω h2 h3
    have := h3.prob
    exact (threes_eq hc φ hl h2).trans_le (mean_bound fun q => val_bound hM φ _ _ _)
  refine ⟨fun ω => (min (A₀ ω) (ENNReal.ofReal M)).toReal, fun ω => (min (B₀ ω) (ENNReal.ofReal M)).toReal,
    (mA.min measurable_const).ennreal_toReal, (mB.min measurable_const).ennreal_toReal, fun ω => hcut _, fun ω => hcut _, ?_, ?_, ?_⟩
  · filter_upwards [bA, below_ker hγ hs] with ω h1 h2
    rw [min_eq_left h1]
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x => val_nonneg hc0 φ _ x)
      ((measurable_val hc φ γ).comp measurable_prodMk_left).aestronglyMeasurable]
    exact congrArg _ (ones_eq φ h2)
  · filter_upwards [bB, below_ker hγ hs, below_good hγ hs] with ω h1 h2 h3
    have := h3.prob
    rw [min_eq_left h1]
    rw [integral_eq_lintegral_of_nonneg_ae (f := val3 c φ γ (half γ s ω)) (ae_of_all _ fun q => val_nonneg hc0 φ _ _)
      ((measurable_val3 hc φ γ).comp measurable_prodMk_left).aestronglyMeasurable]
    exact congrArg _ (threes_eq hc φ hl h2)
  · have hac := P90.tilt_ac γ
    have t : ∀ X : StripNoise → ℝ≥0∞, Measurable X → (∀ᵐ ω ∂stripNoiseLaw, X ω ≤ ENNReal.ofReal M) →
        ∫ ω, (min (X ω) (ENNReal.ofReal M)).toReal ∂diskTilt γ = (∫⁻ ω, X ω ∂diskTilt γ).toReal := fun X mX hX => by
      rw [integral_toReal (mX.min measurable_const).aemeasurable (ae_of_all _ fun ω => (min_le_right _ _).trans_lt ENNReal.ofReal_lt_top)]
      refine congrArg _ (lintegral_congr_ae ?_)
      filter_upwards [hac.ae_le hX] with ω h
      exact min_eq_left h
    rw [t A₀ mA bA, t B₀ mB bB]
    exact congrArg _ (means_eq hγ hs hΨ)

end Real

end CriticalFK.P99
