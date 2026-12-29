import CriticalFK.P35LimitLeft
import CriticalFK.P35DriftB

/-! P35: dominated convergence for the maximum side. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P35
open MoT MoT.S04L1 MoT.S04B2 MoT.S24N8A MoT.Pf.S24_N7

theorem mp_half1 : MeasurePreserving (fun b : TwoSided => b.2.1) twoSided (Measure.pi fun _ : Fin 3 => MoT.wiener) :=
  measurePreserving_fst.comp measurePreserving_snd

theorem mp_half2 : MeasurePreserving (fun b : TwoSided => b.2.2) twoSided (Measure.pi fun _ : Fin 3 => MoT.wiener) :=
  measurePreserving_snd.comp measurePreserving_snd

theorem peakInt_le (a : ℝ) {G : C(ℝ, ℝ) → ℝ≥0} {S : ℝ≥0} {L : ℝ} {C : ℝ≥0} (hG : IsTest G S L C) {B m s : ℝ}
    (hm : m < B) (hs : s ≠ 0) :
    peakInt G a (m, s) ≤ (Icc (-L) B).indicator 1 m * (C * timeBound (|B| + |L|) s) := by
  have hr : 0 ≤ |B| + |L| := by positivity
  have hval (b : TwoSided) : shiftC s (pth a (b, m)) 0 = m - cp 2 a b.2.2 s.toNNReal - cp 2 a b.2.1 (-s).toNNReal := by
    change pth a (b, m) (0 + s) = _
    rw [zero_add, pth_apply]
  have h1 (b : TwoSided) : 0 ≤ cp 2 a b.2.2 s.toNNReal := condPos_nonneg _ _ _ _
  have h2 (b : TwoSided) : 0 ≤ cp 2 a b.2.1 (-s).toNNReal := condPos_nonneg _ _ _ _
  by_cases hmL : m < -L
  · have : peakInt G a (m, s) = 0 := by
      unfold peakInt
      rw [← lintegral_zero]
      refine lintegral_congr fun b => ?_
      have : G (shiftC s (pth a (b, m))) = 0 := hG.low _ (by rw [hval]; linarith [h1 b, h2 b])
      simp [this]
    rw [this]; exact zero_le
  rw [indicator_of_mem (show m ∈ Icc (-L) B from ⟨not_lt.1 hmL, hm.le⟩), Pi.one_apply, one_mul]
  have hC (b : TwoSided) : (G (shiftC s (pth a (b, m))) : ℝ≥0∞) ≤ C := by exact_mod_cast hG.bound _
  -- the event that the path at time `s` is not too low
  set t : ℝ≥0 := ‖s‖₊ with ht
  have ht0 : 0 < t := nnnorm_pos.2 hs
  have hts : (t : ℝ) = |s| := by rw [ht, coe_nnnorm, Real.norm_eq_abs]
  have step : ∀ (i : TwoSided → (Fin 3 → HalfPath)), MeasurePreserving i twoSided (Measure.pi fun _ : Fin 3 => MoT.wiener) →
      (∀ b, cp 2 a (i b) t ≤ m - shiftC s (pth a (b, m)) 0) →
      peakInt G a (m, s) ≤ C * timeBound (|B| + |L|) s := by
    intro i hi hv
    have hE : MeasurableSet {b : Fin 3 → HalfPath | cp 2 a b t ≤ |B| + |L|} :=
      measurableSet_le ((measurable_eval t).comp (measurable_cp 2 a)) measurable_const
    calc peakInt G a (m, s) ≤ ∫⁻ b, C * {b : Fin 3 → HalfPath | cp 2 a b t ≤ |B| + |L|}.indicator 1 (i b) ∂twoSided := by
          refine lintegral_mono fun b => ?_
          by_cases hb : i b ∈ {b : Fin 3 → HalfPath | cp 2 a b t ≤ |B| + |L|}
          · rw [indicator_of_mem hb, Pi.one_apply, mul_one]; exact hC b
          · have h0 : G (shiftC s (pth a (b, m))) = 0 := hG.low _ (by
              have h3 : |B| + |L| < cp 2 a (i b) t := not_le.1 hb
              have h4 := hv b
              linarith [le_abs_self B, le_abs_self L])
            simp [h0]
      _ = C * (Measure.pi fun _ : Fin 3 => MoT.wiener) {b | cp 2 a b t ≤ |B| + |L|} := by
          have hm1 := measurable_one.indicator (β := ℝ≥0∞) hE
          have q1 := lintegral_const_mul (μ := twoSided) (C : ℝ≥0∞) (hm1.comp hi.measurable)
          have q2 := hi.lintegral_comp hm1
          have q3 := lintegral_indicator_one (μ := Measure.pi fun _ : Fin 3 => MoT.wiener) hE
          exact q1.trans (congrArg (fun u => (C : ℝ≥0∞) * u) (q2.trans q3))
      _ ≤ C * timeBound (|B| + |L|) s := by
          refine mul_le_mul_right ((le_min prob_le_one ?_).trans (timeBound_spec hr hs)) _
          have := cp_small a hr ht0
          rwa [hts] at this
  rcases le_total 0 s with h | h
  · refine step _ mp_half2 fun b => ?_
    have e : t = s.toNNReal := by apply NNReal.eq; rw [hts, abs_of_nonneg h, Real.coe_toNNReal _ h]
    rw [hval, e]; linarith [h2 b]
  · refine step _ mp_half1 fun b => ?_
    have e : t = (-s).toNNReal := by apply NNReal.eq; rw [hts, abs_of_nonpos h, Real.coe_toNNReal _ (neg_nonneg.2 h)]
    rw [hval, e]; linarith [h1 b]

theorem continuous_pth_drift (b : TwoSided) (m : ℝ) : Continuous fun a : ℝ => pth a (b, m) := by
  refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
  change Continuous fun p : ℝ × ℝ => m - condPos 2 p.1 b.2.2 p.2.toNNReal - condPos 2 p.1 b.2.1 (-p.2).toNNReal
  unfold condPos
  fun_prop

theorem tendsto_peakInt {G : C(ℝ, ℝ) → ℝ≥0} {S : ℝ≥0} {L : ℝ} {C : ℝ≥0} (hG : IsTest G S L C) {e : ℕ → ℝ}
    (hl : Tendsto e atTop (𝓝 0)) (p : ℝ × ℝ) : Tendsto (fun n => peakInt G (e n) p) atTop (𝓝 (peakInt G 0 p)) := by
  refine tendsto_lintegral_of_dominated_convergence (fun _ => (C : ℝ≥0∞)) (fun n => ?_) (fun n => ?_) ?_ ?_
  · exact hG.meas.comp ((measurable_peakArg (e n)).comp measurable_prodMk_left)
  · exact ae_of_all _ fun b => ENNReal.coe_le_coe.2 (hG.bound _)
  · simp
  · refine ae_of_all _ fun b => ENNReal.tendsto_coe.2 ?_
    have hc : Continuous fun a : ℝ => G (shiftC p.2 (pth a (b, p.1))) := by
      refine hG.cont.comp ?_
      have h : Continuous (shiftC p.2) := by
        refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
        change Continuous fun q : C(ℝ, ℝ) × ℝ => q.1 (q.2 + p.2)
        fun_prop
      exact h.comp (continuous_pth_drift b p.1)
    exact (hc.tendsto 0).comp hl

theorem limit_left (B : ℝ) {G : C(ℝ, ℝ) → ℝ≥0} {S : ℝ≥0} {L : ℝ} {C : ℝ≥0} (hG : IsTest G S L C) {e : ℕ → ℝ}
    (he : ∀ n, 0 < e n) (he1 : ∀ n, e n ≤ 1) (hl : Tendsto e atTop (𝓝 0)) :
    Tendsto (fun n => ∫⁻ p, ENNReal.ofReal (Real.exp (-(e n * p.1))) * peakInt G (e n) p
        ∂((volume.restrict (Iio B)).prod (volume : Measure ℝ))) atTop
      (𝓝 (∫⁻ p, peakInt G 0 p ∂((volume.restrict (Iio B)).prod (volume : Measure ℝ)))) := by
  set r := |B| + |L| with hrdef
  have hr : 0 ≤ r := by positivity
  let D : ℝ × ℝ → ℝ≥0∞ := fun p => (Icc (-L) B).indicator (fun _ => ENNReal.ofReal (Real.exp |L|) * C) p.1 * timeBound r p.2
  have h1 : ∀ᵐ p ∂((volume.restrict (Iio B)).prod (volume : Measure ℝ)), p.1 < B :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Iio)
  have h2 : ∀ᵐ p ∂((volume.restrict (Iio B)).prod (volume : Measure ℝ)), p.2 ≠ 0 :=
    Measure.quasiMeasurePreserving_snd.ae (Measure.ae_ne volume 0)
  refine tendsto_lintegral_of_dominated_convergence D (fun n => ?_) (fun n => ?_) ?_ ?_
  · exact (by fun_prop : Measurable fun p : ℝ × ℝ => ENNReal.ofReal (Real.exp (-(e n * p.1)))).mul (measurable_peakInt hG.meas _)
  · filter_upwards [h1, h2] with p hp1 hp2
    have h3 := peakInt_le (e n) hG hp1 hp2
    simp only [D]
    by_cases hm : p.1 ∈ Icc (-L) B
    · rw [indicator_of_mem hm] at h3 ⊢
      rw [Pi.one_apply, one_mul] at h3
      have h4 : ENNReal.ofReal (Real.exp (-(e n * p.1))) ≤ ENNReal.ofReal (Real.exp |L|) := by
        refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
        have : -p.1 ≤ |L| := by linarith [hm.1, le_abs_self L]
        calc -(e n * p.1) = e n * -p.1 := by ring
          _ ≤ e n * |L| := mul_le_mul_of_nonneg_left this (he n).le
          _ ≤ |L| := mul_le_of_le_one_left (abs_nonneg _) (he1 n)
      calc _ ≤ ENNReal.ofReal (Real.exp |L|) * (C * timeBound r p.2) := mul_le_mul' h4 h3
        _ = _ := (mul_assoc _ _ _).symm
    · rw [indicator_of_notMem hm] at h3 ⊢
      rw [zero_mul, nonpos_iff_eq_zero] at h3
      rw [h3, mul_zero]; exact zero_le
  · have e1 : ∫⁻ p, D p ∂((volume.restrict (Iio B)).prod (volume : Measure ℝ)) =
        (∫⁻ m, (Icc (-L) B).indicator (fun _ => ENNReal.ofReal (Real.exp |L|) * C) m ∂volume.restrict (Iio B)) *
          ∫⁻ s, timeBound r s :=
      lintegral_prod_mul (measurable_const.indicator measurableSet_Icc).aemeasurable (measurable_timeBound r).aemeasurable
    rw [e1, lintegral_indicator_const measurableSet_Icc]
    refine ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.coe_ne_top) ?_) (timeBound_int r hr).ne
    exact ((Measure.restrict_apply_le _ _).trans_lt measure_Icc_lt_top).ne
  · refine ae_of_all _ fun p => ?_
    have t1 : Tendsto (fun n => ENNReal.ofReal (Real.exp (-(e n * p.1)))) atTop (𝓝 1) := by
      have : Continuous fun a : ℝ => ENNReal.ofReal (Real.exp (-(a * p.1))) := ENNReal.continuous_ofReal.comp (by fun_prop)
      have h := (this.tendsto 0).comp hl
      rw [zero_mul, neg_zero, Real.exp_zero, ENNReal.ofReal_one] at h
      exact h
    have hfin : peakInt G 0 p ≠ ∞ := by
      refine ne_top_of_le_ne_top ENNReal.coe_ne_top (?_ : peakInt G 0 p ≤ C)
      calc peakInt G 0 p ≤ ∫⁻ _, (C : ℝ≥0∞) ∂twoSided := lintegral_mono fun b => ENNReal.coe_le_coe.2 (hG.bound _)
        _ = C := by simp
    have h := ENNReal.Tendsto.mul t1 (Or.inl one_ne_zero) (tendsto_peakInt hG hl p) (Or.inr ENNReal.one_ne_top)
    rwa [one_mul] at h

end CriticalFK.P35
