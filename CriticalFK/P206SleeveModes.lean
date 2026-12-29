import CriticalFK.P206RingModes
import CriticalFK.P205Partition

/-! P206: sleeve averages read all annular Fourier modes, without a
boundedness assumption on the harmonic function. -/
noncomputable section
open MeasureTheory Set Filter Topology Complex IGBlueprint Metric
open scoped Real ContDiff
namespace CriticalFK.P206
open S10 P205 IGBlueprint.Lib.N79_1Cmn

/-- Each fixed sleeve lies in a compact subannulus. -/
theorem sleeve_slab_integrable (k : ℕ) {ψ : ℝ → ℝ} (hψ : AngularTest ψ)
    {w : ℂ → ℝ} {r : ℝ} (hk : 2 * sleeveWidth k < 1 - r)
    (hw : ContinuousOn w (Rg r)) :
    Integrable fun p : ℝ × ℝ => prof p.1 * ψ p.2 * w (spot k p) := by
  let K : Set ℂ := {z | 1 - 2 * sleeveWidth k ≤ ‖z‖ ∧ ‖z‖ ≤ 1 - sleeveWidth k}
  have hKc : IsClosed K := (isClosed_le continuous_const continuous_norm).inter
    (isClosed_le continuous_norm continuous_const)
  have hK : IsCompact K := (isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset hKc
    (fun z hz => mem_closedBall_zero_iff.2 (hz.2.trans (by linarith [width_pos k])))
  have hKr : K ⊆ Rg r := fun z hz => ⟨by linarith [hz.1], by linarith [hz.2, width_pos k]⟩
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (hw.mono hKr)
  refine ((weight_integrable hψ).abs.mul_const C).mono'
    (slab_measurable k hψ hk hw) (Eventually.of_forall fun p => ?_)
  by_cases hp : p.1 ∈ Ioo (0 : ℝ) 1
  · have hspot : spot k p ∈ K := by
      simp only [K, mem_ofPred_eq, spot_norm k hp]
      constructor <;> nlinarith [width_pos k, hp.1, hp.2]
    rw [norm_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hC _ hspot) (abs_nonneg _)
  · simp [P205.prof_zero hp]

/-- A scalar function with a boundary limit is determined by its sleeve
averages. Only fixed-sleeve integrability is required. -/
theorem sleeve_average_limit_zero {f : ℝ → ℝ} {L : ℝ}
    (hL : Tendsto f (𝓝[<] 1) (𝓝 L))
    (hi : ∀ᶠ k in atTop, Integrable fun s =>
      prof s * f (1 - sleeveWidth k * (1 + s)))
    (ht : Tendsto (fun k => ∫ s, prof s * f (1 - sleeveWidth k * (1 + s)))
      atTop (𝓝 0)) : L = 0 := by
  by_contra hne
  have hLL : L ^ 2 / 2 < L * L := by nlinarith [sq_pos_of_ne_zero hne]
  obtain ⟨δ, hδ, hδf⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1
    ((hL.const_mul L).eventually (lt_mem_nhds hLL))
  have hbound : ∀ᶠ k in atTop,
      L ^ 2 / 2 ≤ L * ∫ s, prof s * f (1 - sleeveWidth k * (1 + s)) := by
    filter_upwards [hi, width_eventually (mem_Iio.1 hδ)] with k hik hk
    have he : ∫ s, prof s * (L ^ 2 / 2) = L ^ 2 / 2 := by
      rw [integral_mul_const, prof_integral, one_mul]
    rw [← he, ← integral_const_mul]
    apply integral_mono_ae (prof_integrable.mul_const _) (hik.const_mul L)
    exact Eventually.of_forall fun s => by
      by_cases hs : s ∈ Ioo (0 : ℝ) 1
      · have hrad : 1 - sleeveWidth k * (1 + s) ∈ Ioo δ 1 := by
          constructor <;> nlinarith [width_pos k, hs.1, hs.2]
        have := mul_le_mul_of_nonneg_left (hδf hrad).le (prof_nonneg s)
        nlinarith
      · simp [P205.prof_zero hs]
  have := ge_of_tendsto (ht.const_mul L) hbound
  nlinarith [sq_pos_of_ne_zero hne]

def modeTest (n : ℕ) (b : Bool) (σ : ℂ) (t : ℝ) : ℝ :=
  sharp t * part b ((σ * cis t) ^ n)

theorem modeTest_test (n : ℕ) (b : Bool) (σ : ℂ) : AngularTest (modeTest n b σ) := by
  apply angular_of
  cases b
  · exact Complex.reCLM.contDiff.comp ((contDiff_const.mul cis_smooth).pow n)
  · exact Complex.imCLM.contDiff.comp ((contDiff_const.mul cis_smooth).pow n)

theorem mode_part_split {r ρ : ℝ} {w : ℂ → ℝ} (hr : 0 < r)
    (hw : Harmonic (Rg r) w) (hρ : r < ρ) (hρ1 : ρ < 1) (n : ℕ) (b : Bool) :
    part b (mode w n ρ) =
      (∫ t, modeTest n b 1 t * w ((ρ : ℂ) * cis t)) +
        ∫ t, modeTest n b (-1) t * w (-((ρ : ℂ) * cis t)) := by
  have hQ : ContinuousOn (fun ζ : ℂ => w ((ρ : ℂ) * ζ) * part b (ζ ^ n)) (sphere 0 1) := by
    refine ((w_cont hw).comp (continuous_const.mul continuous_id).continuousOn ?_).mul
      ((part_cont b).comp_continuousOn (continuous_pow n).continuousOn)
    intro ζ hζ
    have hn : ‖(ρ : ℂ) * ζ‖ = ρ := by
      rw [norm_mul, mem_sphere_zero_iff_norm.1 hζ, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (hr.trans hρ).le]
    change r < ‖(ρ : ℂ) * ζ‖ ∧ ‖(ρ : ℂ) * ζ‖ < 1
    exact ⟨by rw [hn]; exact hρ, by rw [hn]; exact hρ1⟩
  have hi : IntervalIntegrable
      (fun t : ℝ => (w (circleMap 0 ρ t) : ℂ) * cexp (n * t * I)) volume 0 (2 * π) :=
    ((Complex.continuous_ofReal.comp (circ_cont hr (w_cont hw) hρ hρ1)).mul
      (by fun_prop)).intervalIntegrable _ _
  rw [mode, part_int b hi]
  have hc : ∀ t : ℝ, cis t ^ n = cexp (n * t * I) := by
    intro t
    rw [cis, ← Complex.exp_nat_mul]
    congr 1
    ring
  have hsplit := integral_split hQ
  simp only [circleMap_zero, part_real, ← hc]
  change (∫ t in (0 : ℝ)..2 * π, w ((ρ : ℂ) * cis t) * part b (cis t ^ n)) = _
  rw [hsplit]
  congr 1 <;> apply integral_congr_ae <;> refine Eventually.of_forall fun t => ?_
  · simp only [modeTest, one_mul]; ring
  · simp only [modeTest, neg_one_mul, mul_neg]; ring

theorem sleeve_mode_average {r : ℝ} {w : ℂ → ℝ} (hr : 0 < r)
    (hw : Harmonic (Rg r) w) (k n : ℕ) (b : Bool)
    (hk : 2 * sleeveWidth k < 1 - r) :
    Integrable (fun s => prof s * part b (mode w n (1 - sleeveWidth k * (1 + s)))) ∧
      (∫ s, prof s * part b (mode w n (1 - sleeveWidth k * (1 + s)))) =
        (∫ z, sleeveDensity k (modeTest n b 1) z * w z) +
          ∫ z, sleeveDensity k (modeTest n b (-1)) z * w (-z) := by
  have hwneg : ContinuousOn (fun z => w (-z)) (Rg r) :=
    (w_cont hw).comp continuous_neg.continuousOn (fun z hz => by simpa [Rg] using hz)
  have hi1 := sleeve_slab_integrable k (modeTest_test n b 1) hk (w_cont hw)
  have hi2 := sleeve_slab_integrable k (modeTest_test n b (-1)) hk hwneg
  have he : (fun s => prof s * part b (mode w n (1 - sleeveWidth k * (1 + s)))) =
      fun s => (∫ t, prof s * modeTest n b 1 t * w (spot k (s, t))) +
        ∫ t, prof s * modeTest n b (-1) t * w (-spot k (s, t)) := by
    funext s
    by_cases hs : s ∈ Ioo (0 : ℝ) 1
    · have h1 : r < 1 - sleeveWidth k * (1 + s) := by nlinarith [width_pos k, hs.2]
      have h2 : 1 - sleeveWidth k * (1 + s) < 1 := by nlinarith [width_pos k, hs.1]
      rw [mode_part_split hr hw h1 h2, mul_add]
      simp only [spot, mul_assoc, integral_const_mul]
    · simp [P205.prof_zero hs]
  rw [he]
  refine ⟨hi1.integral_prod_left.add hi2.integral_prod_left, ?_⟩
  rw [integral_add hi1.integral_prod_left hi2.integral_prod_left,
    ← integral_prod _ hi1, ← integral_prod _ hi2,
    sleeve_polar _ (modeTest_test n b 1), sleeve_polar _ (modeTest_test n b (-1))]
  rfl

/-- Two angular tests for each real Fourier coordinate suffice. -/
theorem mode_limit_of_mode_sleeves {r : ℝ} {w : ℂ → ℝ} (hr : 0 < r) (hr1 : r < 1)
    (hw : Harmonic (Rg r) w)
    (n : ℕ)
    (ht : ∀ b : Bool,
      Tendsto (fun k => ∫ z, sleeveDensity k (modeTest n b 1) z * w z) atTop (𝓝 0) ∧
      Tendsto (fun k => ∫ z, sleeveDensity k (modeTest n b (-1)) z * w (-z))
        atTop (𝓝 0)) : Tendsto (mode w n) (𝓝[<] 1) (𝓝 0) := by
  have hzero : ∀ L : ℂ, Tendsto (mode w n) (𝓝[<] 1) (𝓝 L) → L = 0 := by
    intro L hL
    have hp : ∀ b : Bool, part b L = 0 := by
      intro b
      apply sleeve_average_limit_zero (((part_cont b).tendsto L).comp hL)
      · filter_upwards [width_eventually hr1] with k hk
        exact (sleeve_mode_average hr hw k n b hk).1
      · have h3 := (ht b).1.add (ht b).2
        rw [add_zero] at h3
        refine h3.congr' ?_
        filter_upwards [width_eventually hr1] with k hk
        exact (sleeve_mode_average hr hw k n b hk).2.symm
    exact Complex.ext (by simpa [part] using hp false) (by simpa [part] using hp true)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · obtain ⟨a, b, hab⟩ := mode_zero hr hw
    have hc : ContinuousAt (fun ρ : ℝ => ((a + b * Real.log ρ : ℝ) : ℂ)) 1 :=
      Complex.continuous_ofReal.continuousAt.comp
        (continuousAt_const.add (continuousAt_const.mul (Real.continuousAt_log one_ne_zero)))
    have hl := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio (1 : ℝ)))
    have hl' : Tendsto (mode w 0) (𝓝[<] 1) (𝓝 ((a + b * Real.log 1 : ℝ) : ℂ)) :=
      hl.congr' ((near_one hr1).mono fun ρ hρ => (hab ρ hρ.1 hρ.2).symm)
    rwa [hzero _ hl'] at hl'
  · obtain ⟨a, b, hab⟩ := mode_pos hr hw hn.ne'
    have hc : ContinuousAt (fun ρ : ℝ => a * (ρ : ℂ) ^ n + b * ((ρ : ℂ) ^ n)⁻¹) 1 := by
      have hpow := (Complex.continuous_ofReal.pow n).continuousAt (x := (1 : ℝ))
      exact (continuousAt_const.mul hpow).add
        (continuousAt_const.mul (hpow.inv₀ (by simp)))
    have hl := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio (1 : ℝ)))
    have hl' : Tendsto (mode w n) (𝓝[<] 1)
        (𝓝 (a * ((1 : ℝ) : ℂ) ^ n + b * (((1 : ℝ) : ℂ) ^ n)⁻¹)) :=
      hl.congr' ((near_one hr1).mono fun ρ hρ => (hab ρ hρ.1 hρ.2).symm)
    rwa [hzero _ hl'] at hl'

/-- Vanishing angular sleeves imply vanishing Fourier boundary values. -/
theorem mode_limit_of_sleeves {r : ℝ} {w : ℂ → ℝ} (hr : 0 < r) (hr1 : r < 1)
    (hw : Harmonic (Rg r) w)
    (ht : ∀ θ : ℝ, ∀ ψ : ℝ → ℝ, AngularTest ψ →
      Tendsto (fun k => ∫ z, sleeveDensity k ψ z * w (cis θ * z)) atTop (𝓝 0))
    (n : ℕ) : Tendsto (mode w n) (𝓝[<] 1) (𝓝 0) := by
  apply mode_limit_of_mode_sleeves hr hr1 hw n
  intro b
  constructor
  · simpa [cis] using ht 0 _ (modeTest_test n b 1)
  · simpa [cis] using ht Real.pi _ (modeTest_test n b (-1))

/-- The countable Fourier family determines the harmonic boundary limit. -/
theorem harmonic_vanish_of_mode_sleeves {r : ℝ} {w : ℂ → ℝ}
    (hr : 0 ≤ r) (hr1 : r < 1) (hw : Harmonic (Rg r) w)
    (ht : ∀ n : ℕ, ∀ b : Bool,
      Tendsto (fun k => ∫ z, sleeveDensity k (modeTest n b 1) z * w z) atTop (𝓝 0) ∧
      Tendsto (fun k => ∫ z, sleeveDensity k (modeTest n b (-1)) z * w (-z))
        atTop (𝓝 0))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ ρ < 1, ∀ z : ℂ, ρ < ‖z‖ → ‖z‖ < 1 → |w z| < ε := by
  let r' : ℝ := (r + 1) / 2
  have hr' : r < r' := by dsimp [r']; linarith
  have hr'1 : r' < 1 := by dsimp [r']; linarith
  have hw' : Harmonic (Rg r') w := fun z hz => hw z ⟨hr'.trans hz.1, hz.2⟩
  exact ring_zero_of_mode_limits (hr.trans_lt hr') hr'1 hw'
    (fun n => mode_limit_of_mode_sleeves (hr.trans_lt hr') hr'1 hw' n (ht n)) ε hε

/-- The boundary implication needed for a harmonic remainder: no prior
boundedness is assumed. -/
theorem harmonic_vanish_of_sleeves {r : ℝ} {w : ℂ → ℝ} (hr : 0 ≤ r) (hr1 : r < 1)
    (hw : Harmonic (Rg r) w)
    (ht : ∀ θ : ℝ, ∀ ψ : ℝ → ℝ, AngularTest ψ →
      Tendsto (fun k => ∫ z, sleeveDensity k ψ z * w (cis θ * z)) atTop (𝓝 0))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ ρ < 1, ∀ z : ℂ, ρ < ‖z‖ → ‖z‖ < 1 → |w z| < ε := by
  let r' : ℝ := (r + 1) / 2
  have hr' : r < r' := by dsimp [r']; linarith
  have hr'1 : r' < 1 := by dsimp [r']; linarith
  have hw' : Harmonic (Rg r') w := fun z hz => hw z ⟨hr'.trans hz.1, hz.2⟩
  exact ring_zero_of_mode_limits (hr.trans_lt hr') hr'1 hw'
    (mode_limit_of_sleeves (hr.trans_lt hr') hr'1 hw' ht) ε hε

end CriticalFK.P206
