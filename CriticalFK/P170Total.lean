import CriticalFK.P170CutLaw
import CriticalFK.P170Pairs

/-! P170: the separated count is twice the mean number of loops which separate two
samples of the area; almost surely no loop passes through the pole or a sample. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P170
open S08 ST3
open ST2 (SphereProbability reembeddedArea normalizingMap DistinctMarks State subcriticalLaw
  subcriticalSamples subcriticalState SubcriticalSetup)
open IGBlueprint (pt pole)

variable {P : Measure State} {ν : Measure LoopCollection} [SFinite P] [SFinite ν]

/-- Almost sure properties of marked loops, one sphere and one collection at a time. -/
theorem twoSided_ae (h : ∀ᵐ x ∂loopPalm P ν, TwoSided x) :
    ∀ᵐ s ∂P, ∀ᵐ Γ ∂ν, ∀ᵐ η ∂loopCounting Γ, TwoSided (s, η, false) := by
  have hm := measurableSet_twoSided
  have hf : Measurable (({x : PalmPoint | TwoSided x}ᶜ).indicator (1 : PalmPoint → ℝ≥0∞)) :=
    measurable_one.indicator hm.compl
  have h1 : ∫⁻ x, ({x : PalmPoint | TwoSided x}ᶜ).indicator (1 : PalmPoint → ℝ≥0∞) (forgetPalm x)
      ∂decoratedLoopPalm P ν = 0 := by
    rw [← lintegral_map hf measurable_forget, ← loopPalm_eq, lintegral_indicator_one hm.compl]
    exact h
  let k : Kernel (State × LoopCollection) Loop := countingKernel.comap Prod.snd measurable_snd
  have hF : Measurable (fun q : (State × LoopCollection) × Loop =>
      ({x : PalmPoint | TwoSided x}ᶜ).indicator (1 : PalmPoint → ℝ≥0∞) (q.1.1, q.2, false)) :=
    hf.comp (measurable_fst.fst.prodMk (measurable_snd.prodMk measurable_const))
  have hG : Measurable (fun q : State × LoopCollection => ∫⁻ η,
      ({x : PalmPoint | TwoSided x}ᶜ).indicator (1 : PalmPoint → ℝ≥0∞) (q.1, η, false)
        ∂loopCounting q.2) := hF.lintegral_kernel_prod_right' (κ := k)
  have hf' : Measurable (fun x : DecoratedPalmPoint =>
      ({x : PalmPoint | TwoSided x}ᶜ).indicator (1 : PalmPoint → ℝ≥0∞) (forgetPalm x)) :=
    hf.comp measurable_forget
  rw [decorated_lintegral P ν hf'] at h1
  have h2 : ∫⁻ s, ∫⁻ Γ, ∫⁻ η, ({x : PalmPoint | TwoSided x}ᶜ).indicator (1 : PalmPoint → ℝ≥0∞)
      (s, η, false) ∂loopCounting Γ ∂ν ∂P = 0 := by
    have h3 : 2⁻¹ * ∫⁻ s, ∫⁻ Γ, ∫⁻ η, ({x : PalmPoint | TwoSided x}ᶜ).indicator
        (1 : PalmPoint → ℝ≥0∞) (s, η, false) ∂loopCounting Γ ∂ν ∂P ≤ 0 := by
      rw [← h1, ← lintegral_const_mul' _ _ (by simp)]
      refine lintegral_mono fun s => ?_
      rw [← lintegral_const_mul' _ _ (by simp)]
      refine lintegral_mono fun Γ => ?_
      rw [← lintegral_const_mul' _ _ (by simp)]
      refine lintegral_mono fun η => ?_
      rw [fairSide_lintegral]
      exact le_self_add
    simpa using h3
  have h4 := (lintegral_eq_zero_iff hG.lintegral_prod_right').1 h2
  filter_upwards [h4] with s hs
  have h5 := (lintegral_eq_zero_iff (hG.comp measurable_prodMk_left)).1 hs
  filter_upwards [h5] with Γ hΓ
  have h6 : Measurable (fun η : Loop =>
      ({x : PalmPoint | TwoSided x}ᶜ).indicator (1 : PalmPoint → ℝ≥0∞) (s, η, false)) :=
    hf.comp (measurable_const.prodMk (measurable_id.prodMk measurable_const))
  filter_upwards [(lintegral_eq_zero_iff h6).1 hΓ] with η hη
  by_contra hn
  have : ((s, η, false) : PalmPoint) ∈ {x : PalmPoint | TwoSided x}ᶜ := hn
  simp [indicator_of_mem this] at hη

theorem no_pole (hP : P ≠ 0) (h : ∀ᵐ x ∂loopPalm P ν, TwoSided x) :
    ∀ᵐ Γ ∂ν, ∀ i : Occurrence Γ, (OnePoint.infty : Sph) ∉ (occurrenceLoop i).trace := by
  have : (ae P).NeBot := ae_neBot.2 hP
  obtain ⟨s, hs⟩ := (twoSided_ae h).exists
  have hm : MeasurableSet {η : Loop | (OnePoint.infty : Sph) ∉ η.trace} :=
    ((measurable_id.prodMk measurable_const) measurableSet_trace).compl
  filter_upwards [hs] with Γ hΓ i
  have h1 : ∀ᵐ η ∂loopCounting Γ, (OnePoint.infty : Sph) ∉ η.trace := by
    filter_upwards [hΓ] with η hη
    have h2 : 0 < sideArea (s, η, true) := by
      have := hη.2
      simp only [Bool.not_false] at this
      rw [this]; linarith [hη.1.2]
    have h3 : (outer η).Nonempty := by
      by_contra hn
      rw [not_nonempty_iff_eq_empty] at hn
      have : sideArea (s, η, true) = 0 := by
        change ((s.2 : Measure Sph) (outer η)).toReal = 0
        rw [hn, measure_empty, ENNReal.toReal_zero]
      linarith
    obtain ⟨y, hy⟩ := h3
    exact (infty_mem_of_outer hy).2
  have h4 : loopCounting Γ {η : Loop | (OnePoint.infty : Sph) ∉ η.trace}ᶜ = 0 := h1
  rw [loopCounting, Measure.sum_apply _ hm.compl, ENNReal.tsum_eq_zero] at h4
  have h5 := h4 i
  rw [Measure.dirac_apply' _ hm.compl] at h5
  by_contra hn
  have : occurrenceLoop i ∈ {η : Loop | (OnePoint.infty : Sph) ∉ η.trace}ᶜ := fun h => h hn
  simp [indicator_of_mem this] at h5

theorem measurable_crossing_pair (lo hi : ℝ≥0∞) (μ : SphereProbability) :
    Measurable (fun q : Loop × (Sph × Sph) => crossing lo hi μ q.2.1 q.2.2 q.1) := by
  refine Measurable.ite ?_ measurable_const measurable_const
  exact ((measurable_fst.prodMk measurable_snd.fst) measurableSet_inner).inter
    (((measurable_fst.prodMk measurable_snd.snd) measurableSet_outer).inter
      ((measurable_innerArea μ).comp measurable_fst measurableSet_Icc))

/-- Two samples of the area and the loops which separate them. -/
theorem pair_swap (lo hi : ℝ≥0∞) (μ : SphereProbability) :
    ∫⁻ Γ, ∫⁻ η, ∫⁻ x, ∫⁻ y, crossing lo hi μ x y η ∂(μ : Measure Sph) ∂(μ : Measure Sph)
        ∂loopCounting Γ ∂ν =
      ∫⁻ x, ∫⁻ y, meanSum ν (crossing lo hi μ x y) ∂(μ : Measure Sph) ∂(μ : Measure Sph) := by
  let L : Measure Loop := ν.bind countingKernel
  have hL {g : Loop → ℝ≥0∞} (hg : Measurable g) : ∫⁻ η, g η ∂L = ∫⁻ Γ, ∫⁻ η, g η ∂loopCounting Γ ∂ν :=
    Measure.lintegral_bind countingKernel.measurable.aemeasurable hg.aemeasurable
  have hc := measurable_crossing_pair lo hi μ
  have hin : Measurable (fun η : Loop => ∫⁻ z : Sph × Sph, crossing lo hi μ z.1 z.2 η
      ∂(μ : Measure Sph).prod (μ : Measure Sph)) := hc.lintegral_prod_right'
  have e (η : Loop) : ∫⁻ x, ∫⁻ y, crossing lo hi μ x y η ∂(μ : Measure Sph) ∂(μ : Measure Sph) =
      ∫⁻ z : Sph × Sph, crossing lo hi μ z.1 z.2 η ∂(μ : Measure Sph).prod (μ : Measure Sph) :=
    (lintegral_prod _ (hc.comp measurable_prodMk_left).aemeasurable).symm
  simp only [e]
  rw [← hL hin, lintegral_lintegral_swap hc.aemeasurable]
  have hs : Measurable (fun z : Sph × Sph => ∫⁻ η, crossing lo hi μ z.1 z.2 η ∂L) :=
    hc.lintegral_prod_left'
  rw [lintegral_prod _ hs.aemeasurable]
  refine lintegral_congr fun x => lintegral_congr fun y => ?_
  rw [hL (measurable_crossing lo hi μ x y)]
  exact lintegral_congr fun Γ => count_sum (measurable_crossing lo hi μ x y)

theorem weight_split {ε v : ℝ} (h0 : 0 < v) (h1 : v < 1) :
    2⁻¹ * (separationWeight v * (Icc ε (1 - ε)).indicator 1 v) +
      2⁻¹ * (separationWeight (1 - v) * (Icc ε (1 - ε)).indicator 1 (1 - v)) =
      2 * (if v ∈ Icc ε (1 - ε) then ENNReal.ofReal v * ENNReal.ofReal (1 - v) else 0) := by
  have e1 : separationWeight (1 - v) = separationWeight v := by
    unfold separationWeight; congr 1; ring
  have e2 : (Icc ε (1 - ε)).indicator (1 : ℝ → ℝ≥0∞) (1 - v) = (Icc ε (1 - ε)).indicator 1 v := by
    have : (1 - v ∈ Icc ε (1 - ε)) ↔ v ∈ Icc ε (1 - ε) := by
      constructor <;> rintro ⟨a, b⟩ <;> constructor <;> linarith
    simp only [indicator, this, Pi.one_apply]
  rw [e1, e2, ← add_mul, ENNReal.inv_two_add_inv_two, one_mul]
  by_cases h : v ∈ Icc ε (1 - ε)
  · rw [indicator_of_mem h, ite_eq_left h, Pi.one_apply, mul_one, separationWeight,
      ← ENNReal.ofReal_mul h0.le, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp,
      ← ENNReal.ofReal_mul (by norm_num)]
    congr 1; ring
  · rw [indicator_of_notMem h, ite_eq_right h, mul_zero, mul_zero]

/-- **The separated count through two samples.** -/
theorem total_count (h : ∀ᵐ x ∂loopPalm P ν, TwoSided x) {ε : ℝ} (hε : ε ∈ Ioo (0 : ℝ) (1 / 2)) :
    separatedPalm (loopPalm P ν) {x | sideArea x ∈ Icc ε (1 - ε)} =
      2 * ∫⁻ s, ∫⁻ x, ∫⁻ y, meanSum ν
        (crossing (ENNReal.ofReal ε) (ENNReal.ofReal (1 - ε)) s.2 x y)
          ∂(s.2 : Measure Sph) ∂(s.2 : Measure Sph) ∂P := by
  have hI : MeasurableSet (Icc ε (1 - ε)) := measurableSet_Icc
  have hw : Measurable fun x : PalmPoint =>
      separationWeight (sideArea x) * (Icc ε (1 - ε)).indicator 1 (sideArea x) :=
    (measurable_separationWeight.comp measurable_sideArea).mul
      ((measurable_one.indicator hI).comp measurable_sideArea)
  have e1 : separatedPalm (loopPalm P ν) {x | sideArea x ∈ Icc ε (1 - ε)} =
      ∫⁻ x, separationWeight (sideArea x) * (Icc ε (1 - ε)).indicator 1 (sideArea x)
        ∂loopPalm P ν := by
    have hs : MeasurableSet {x | sideArea x ∈ Icc ε (1 - ε)} := measurable_sideArea hI
    rw [separatedPalm, withDensity_apply _ hs, ← lintegral_indicator hs]
    refine lintegral_congr fun x => ?_
    by_cases hx : sideArea x ∈ Icc ε (1 - ε)
    · rw [indicator_of_mem (by exact hx), indicator_of_mem hx, Pi.one_apply, mul_one]
    · rw [indicator_of_notMem (by exact hx), indicator_of_notMem hx, mul_zero]
  have hw' : Measurable (fun x : DecoratedPalmPoint => separationWeight (sideArea (forgetPalm x)) *
      (Icc ε (1 - ε)).indicator 1 (sideArea (forgetPalm x))) := hw.comp measurable_forget
  rw [e1, loopPalm_eq, lintegral_map hw measurable_forget, decorated_lintegral P ν hw', ← lintegral_const_mul' _ _ (by simp)]
  refine lintegral_congr_ae ?_
  filter_upwards [twoSided_ae h] with s hs
  rw [← pair_swap, ← lintegral_const_mul' _ _ (by simp)]
  refine lintegral_congr_ae ?_
  filter_upwards [hs] with Γ hΓ
  rw [← lintegral_const_mul' _ _ (by simp)]
  refine lintegral_congr_ae ?_
  filter_upwards [hΓ] with η hη
  rw [fairSide_lintegral]
  set v := sideArea (s, η, false) with hv
  have hv' : sideArea (s, η, true) = 1 - v := hη.2
  simp only [forgetPalm]
  rw [hv', ← hv, weight_split hη.1.1 hη.1.2]
  congr 1
  have a1 : (s.2 : Measure Sph) (loopInterior η) = ENNReal.ofReal v :=
    (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
  have a2 : (s.2 : Measure Sph) (outer η) = ENNReal.ofReal (1 - v) := by
    rw [← hv']; exact (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
  have hiff : (s.2 : Measure Sph) (loopInterior η) ∈
      Icc (ENNReal.ofReal ε) (ENNReal.ofReal (1 - ε)) ↔ v ∈ Icc ε (1 - ε) := by
    rw [a1, mem_Icc, mem_Icc, ENNReal.ofReal_le_ofReal_iff hη.1.1.le,
      ENNReal.ofReal_le_ofReal_iff (by linarith [hε.2])]
  have mi : MeasurableSet (loopInterior η) := measurable_prodMk_left measurableSet_inner
  have mo : MeasurableSet (outer η) := isOpen_outer.measurableSet.preimage measurable_prodMk_left
  by_cases hin : v ∈ Icc ε (1 - ε)
  · have e (x y : Sph) : crossing (ENNReal.ofReal ε) (ENNReal.ofReal (1 - ε)) s.2 x y η =
        (loopInterior η).indicator 1 x * (outer η).indicator 1 y := by
      unfold crossing
      simp only [hiff, hin, and_true, indicator, Pi.one_apply]
      by_cases hx : x ∈ loopInterior η <;> by_cases hy : y ∈ outer η <;> simp [hx, hy]
    simp only [e]
    simp only [lintegral_const_mul _ (measurable_one.indicator mo), lintegral_indicator_one mo]
    rw [lintegral_mul_const _ (measurable_one.indicator mi), lintegral_indicator_one mi, a1, a2,
      ite_eq_left hin]
  · have e (x y : Sph) : crossing (ENNReal.ofReal ε) (ENNReal.ofReal (1 - ε)) s.2 x y η = 0 := by
      unfold crossing
      simp only [hiff, hin, and_false, ite_false]
    simp only [e, lintegral_zero, mul_zero]
    exact ite_eq_right hin

end CriticalFK.P170
