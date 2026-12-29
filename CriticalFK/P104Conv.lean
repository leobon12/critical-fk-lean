import CriticalFK.P104Canon
import IGBlueprint.Lib.N40_1FinSeq

/-! P104: continuity of the canonical field in the chart, the mark and the area measure. -/
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint MoT
open scoped ENNReal
namespace CriticalFK.P104
open S04
open MoT.Sk26 (rootAt)
open MoT.S26TR4 (measurable_rootAt)
open IGBlueprint.Lib.N40_1Fin (CV cv_of_tluo cv_deriv)

/-- **A distribution read in convergent charts converges.** -/
theorem chg_tendsto (γ : ℝ) {Fn : ℕ → ℂ → ℂ} {F : ℂ → ℂ} (hn : ∀ᶠ n in atTop, Conf (Fn n) hWin dWin) (hF : Conf F hWin dWin)
    (h : CV IGBlueprint.H Fn F) (T : S04.DiskField) (φ : HTest) :
    Tendsto (fun n => chg γ hWin (Fn n) T φ) atTop (𝓝 (chg γ hWin F T φ)) := by
  classical
  have hO : IsOpen IGBlueprint.H := QuantumZipper.isOpen_H
  set H0 : HField := chg γ hWin S04.cayley T with hH0
  have key : ∀ {G : ℂ → ℂ}, Conf G hWin dWin → chg γ hWin G T = chg γ hWin (uncayley ∘ G) H0 := fun {G} hG => by
    rw [hH0, chg_comp γ P88.conf_cayley (P88.conf_uncayley.comp hG)]
    refine S03S2.chg_congr' γ (fun z hz => ?_) T
    exact (P88.cayley_uncayley (P88.ne_one_of (P88.mem_disk.1 (hG.maps hz)))).symm
  set Gn : ℕ → ℂ → ℂ := fun n => if Conf (Fn n) hWin dWin then uncayley ∘ Fn n else uncayley ∘ F with hGn
  have cG : ∀ n, Conf (Gn n) hWin hWin := fun n => by
    rw [hGn]; dsimp only; split_ifs with h1
    exacts [P88.conf_uncayley.comp h1, P88.conf_uncayley.comp hF]
  have cG0 := P88.conf_uncayley.comp hF
  have hcv : CV IGBlueprint.H Gn (uncayley ∘ F) := by
    have h1 : CV IGBlueprint.H (fun n => uncayley ∘ Fn n) (uncayley ∘ F) := fun z hz => by
      have h2 : ContinuousAt uncayley (F z) := by
        unfold uncayley
        exact (continuousAt_const.mul (continuousAt_const.add continuousAt_id)).div (continuousAt_const.sub continuousAt_id)
          (sub_ne_zero.2 (P88.ne_one_of (P88.mem_disk.1 (hF.maps hz))).symm)
      exact h2.tendsto.comp (h z hz)
    exact h1.congr_ev (hn.mono fun n h2 => by rw [hGn]; simp only [h2, ite_true])
  have hd : CV IGBlueprint.H (fun n => corr γ (Gn n)) (corr γ (uncayley ∘ F)) := fun z hz => by
    have h1 := cv_deriv hO hcv (fun n => (cG n).diff) z hz
    exact (h1.norm.log (norm_ne_zero_iff.2 (cG0.deriv_ne hz))).const_mul _
  have h3 := Lib.N40_1Fin.pull_tendsto' (fn := Gn) (f := uncayley ∘ F) (An := fun n => corr γ (Gn n)) (A := corr γ (uncayley ∘ F))
    (.of_forall fun n => ⟨⟨(cG n).diff, (cG n).inj, (cG n).maps⟩, (cG n).corr_cont γ⟩) ⟨cG0.diff, cG0.inj, cG0.maps⟩ hcv hd H0 φ
  rw [key hF]
  refine h3.congr' (hn.mono fun n h1 => ?_)
  show _ = chg γ hWin (Fn n) T φ
  rw [key h1]
  have : Gn n = uncayley ∘ Fn n := by rw [hGn]; simp only [h1, ite_true]
  rw [this]; rfl

/-- Convergence of the maps `back`. -/
theorem back_tendsto {sn bn : ℕ → ℝ} {s b : ℝ} {yn : ℕ → ℂ} {y : ℂ} (hs : Tendsto sn atTop (𝓝 s)) (hb : Tendsto bn atTop (𝓝 b))
    (hy : Tendsto yn atTop (𝓝 y)) : CV IGBlueprint.H (fun n => back (sn n) (bn n) (yn n)) (back s b y) := fun w hw => by
  have hw' : 0 < w.im := hw
  have h1 : Tendsto (fun p : ℕ × ℂ => ((Real.exp (-sn p.1) : ℝ) : ℂ) * (p.2 - (bn p.1 : ℂ))) (atTop ×ˢ 𝓝 w)
      (𝓝 (((Real.exp (-s) : ℝ) : ℂ) * (w - b))) := by
    refine Tendsto.mul ?_ (tendsto_snd.sub ?_)
    · exact (Complex.continuous_ofReal.tendsto _).comp ((Real.continuous_exp.tendsto _).comp (hs.neg.comp tendsto_fst))
    · exact (Complex.continuous_ofReal.tendsto _).comp (hb.comp tendsto_fst)
  have h2 : ContinuousAt S04.cayley (((Real.exp (-s) : ℝ) : ℂ) * (w - b)) := by
    unfold S04.cayley
    refine (continuousAt_id.sub continuousAt_const).div (continuousAt_id.add continuousAt_const) fun h => ?_
    have h3 := congrArg Complex.im h
    have h4 := inner_mem (s := s) (b := b) hw'
    simp only [Complex.add_im, Complex.I_im, Complex.zero_im] at h3
    linarith
  exact (hy.comp tendsto_fst).mul (h2.tendsto.comp h1)

/-- The canonical field of a pulled field converges, given the gauges. -/
theorem canon_tendsto (γ : ℝ) {fn : ℕ → ℂ → ℂ} {f : ℂ → ℂ} {mn : ℕ → Measure ℂ} {m : Measure ℂ} {yn : ℕ → ℂ} {y : ℂ}
    (hfn : ∀ᶠ n in atTop, Conf (fn n) dWin dWin) (hf : Conf f dWin dWin)
    (hc : TendstoLocallyUniformlyOn fn f atTop (Metric.ball 0 1)) (hyn : ∀ᶠ n in atTop, ‖yn n‖ = 1) (hy : ‖y‖ = 1)
    (h1 : Tendsto yn atTop (𝓝 y)) (h2 : Tendsto (fun n => gs (mn n) (yn n)) atTop (𝓝 (gs m y)))
    (h3 : Tendsto (fun n => gb (mn n) (yn n)) atTop (𝓝 (gb m y))) (u : S04.DiskField) (φ : HTest) :
    Tendsto (fun n => canon γ (chg γ dWin (fn n) u) (mn n) (yn n) φ) atTop (𝓝 (canon γ (chg γ dWin f u) m y φ)) := by
  have e : points dWin = Metric.ball (0 : ℂ) 1 := by ext z; rw [P88.mem_disk, mem_ball_zero_iff]
  have hfc : ContinuousOn f (Metric.ball 0 1) := by rw [← e]; exact hf.diff.continuousOn
  have h4 : CV (Metric.ball 0 1) fn f := cv_of_tluo hc Metric.isOpen_ball hfc
  have h5 := h4.comp_cv (back_tendsto h2 h3 h1) fun w hw => mem_ball_zero_iff.2 (back_lt hy _ _ hw)
  have h6 : canon γ (chg γ dWin f u) m y = chg γ hWin (f ∘ back (gs m y) (gb m y) y) u := chg_comp γ hf (conf_back hy _ _) u
  rw [h6]
  refine (chg_tendsto γ (Fn := fun n => fn n ∘ back (gs (mn n) (yn n)) (gb (mn n) (yn n)) (yn n)) ?_ (hf.comp (conf_back hy _ _)) h5 u φ).congr' ?_
  · filter_upwards [hfn, hyn] with n k1 k2 using k1.comp (conf_back k2 _ _)
  · filter_upwards [hfn, hyn] with n k1 k2
    show _ = chg γ hWin _ (chg γ dWin (fn n) u) φ
    rw [chg_comp γ k1 (conf_back k2 _ _)]

/-! ### The gauges -/

section Gauge
variable {μ : Measure ℂ} [IsFiniteMeasure μ] {Un : ℕ → Set ℂ} {U : Set ℂ}

/-- Dominated convergence on increasing sets. -/
theorem dom_conv (hUn : ∀ n, MeasurableSet (Un n)) (hU : MeasurableSet U) (hsub : ∀ n, Un n ⊆ U) (hev : ∀ p ∈ U, ∀ᶠ n in atTop, p ∈ Un n)
    {hn : ℕ → ℂ → ℝ} {h : ℂ → ℝ} (hm : ∀ n, AEStronglyMeasurable (hn n) (μ.restrict (Un n))) {C : ℝ} (hC : ∀ n p, ‖hn n p‖ ≤ C)
    (hl : ∀ p ∈ U, Tendsto (fun n => hn n p) atTop (𝓝 (h p))) :
    Tendsto (fun n => ∫ p in Un n, hn n p ∂μ) atTop (𝓝 (∫ p in U, h p ∂μ)) := by
  simp only [← integral_indicator (hUn _), ← integral_indicator hU]
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 0)
  refine tendsto_integral_of_dominated_convergence (fun _ => C) (fun n => (aestronglyMeasurable_indicator_iff (hUn n)).2 (hm n))
    (integrable_const C) (fun n => .of_forall fun p => ?_) (.of_forall fun p => ?_)
  · by_cases hp : p ∈ Un n
    · rw [indicator_of_mem hp]; exact hC n p
    · rw [indicator_of_notMem hp, norm_zero]; exact hC0
  · by_cases hp : p ∈ U
    · rw [indicator_of_mem hp]
      exact (hl p hp).congr' ((hev p hp).mono fun n h1 => (indicator_of_mem h1 _).symm)
    · rw [indicator_of_notMem hp]
      exact tendsto_const_nhds.congr fun n => (indicator_of_notMem (fun h1 => hp (hsub n h1)) _).symm

theorem ne_zero_ev (hUn : ∀ n, MeasurableSet (Un n)) (hU : MeasurableSet U) (hsub : ∀ n, Un n ⊆ U) (hev : ∀ p ∈ U, ∀ᶠ n in atTop, p ∈ Un n)
    (h0 : μ U ≠ 0) : ∀ᶠ n in atTop, μ (Un n) ≠ 0 := by
  have h1 := dom_conv (μ := μ) hUn hU hsub hev (hn := fun _ _ => (1 : ℝ)) (h := fun _ => 1) (fun n => aestronglyMeasurable_const) (C := 1)
    (fun _ _ => by simp) fun _ _ => tendsto_const_nhds
  simp only [setIntegral_const, smul_eq_mul, mul_one] at h1
  have h2 : 0 < μ.real U := ENNReal.toReal_pos h0 (measure_ne_top _ _)
  filter_upwards [h1.eventually (lt_mem_nhds h2)] with n h3 h4
  rw [measureReal_def, h4] at h3; simp at h3

/-- Convergence of the centre, for observables which converge on `U`. -/
theorem cen_conv (hUn : ∀ n, MeasurableSet (Un n)) (hU : MeasurableSet U) (hsub : ∀ n, Un n ⊆ U) (hev : ∀ p ∈ U, ∀ᶠ n in atTop, p ∈ Un n)
    (h0 : μ U ≠ 0) {Gn : ℕ → ℂ → ℂ} {G : ℂ → ℂ} (hGn : ∀ n, AEMeasurable (Gn n) (μ.restrict (Un n))) (hG : AEMeasurable G (μ.restrict U))
    {Xn : ℕ → ℂ → ℝ} {X : ℂ → ℝ} (hXn : ∀ n, Measurable (Xn n)) (hX : Measurable X)
    (hl : ∀ p ∈ U, Tendsto (fun n => Xn n (Gn n p)) atTop (𝓝 (X (G p)))) :
    Tendsto (fun n => cen ((μ.restrict (Un n)).map (Gn n)) (Xn n)) atTop (𝓝 (cen ((μ.restrict U).map G) X)) := by
  have hr : μ.restrict U ≠ 0 := fun h => h0 (Measure.restrict_eq_zero.1 h)
  refine cen_tendsto ?_ hX.aestronglyMeasurable (.of_forall fun n => inferInstance) ?_ (.of_forall fun n => (hXn n).aestronglyMeasurable) fun t => ?_
  · rwa [Ne, Measure.map_eq_zero_iff hG]
  · filter_upwards [ne_zero_ev hUn hU hsub hev h0] with n h1
    rw [Ne, Measure.map_eq_zero_iff (hGn n)]; exact fun h => h1 (Measure.restrict_eq_zero.1 h)
  · have e : ∀ {V : Set ℂ} {K : ℂ → ℂ} {Y : ℂ → ℝ}, AEMeasurable K (μ.restrict V) → Measurable Y →
        bal ((μ.restrict V).map K) Y t = ∫ p in V, Real.arctan (t + Y (K p)) ∂μ := fun hK hY => by
      unfold bal
      exact integral_map hK (Real.measurable_arctan.comp (measurable_const.add hY)).aestronglyMeasurable
    rw [e hG hX]
    simp only [e (hGn _) (hXn _)]
    refine dom_conv hUn hU hsub hev (fun n => ?_) (C := Real.pi / 2) (fun n p => arctan_bd _) fun p hp => ?_
    · exact (Real.measurable_arctan.comp (measurable_const.add (hXn n))).aestronglyMeasurable.comp_aemeasurable (hGn n)
    · exact (Real.continuous_arctan.tendsto _).comp ((hl p hp).const_add t)

theorem rootAt_tendsto {yn wn : ℕ → ℂ} {y w : ℂ} (hy : ‖y‖ = 1) (hw : ‖w‖ < 1) (h1 : Tendsto yn atTop (𝓝 y)) (h2 : Tendsto wn atTop (𝓝 w)) :
    Tendsto (fun n => rootAt (yn n) (wn n)) atTop (𝓝 (rootAt y w)) := by
  unfold rootAt
  exact (tendsto_const_nhds.mul (h1.add h2)).div (h1.sub h2) (sub_ne_zero.2 fun h => by rw [← h, hy] at hw; exact lt_irrefl _ hw)

/-- **Convergence of the gauges.** -/
theorem gauge_conv (hUn : ∀ n, MeasurableSet (Un n)) (hU : MeasurableSet U) (hsub : ∀ n, Un n ⊆ U) (hev : ∀ p ∈ U, ∀ᶠ n in atTop, p ∈ Un n)
    (h0 : μ U ≠ 0) {Gn : ℕ → ℂ → ℂ} {G : ℂ → ℂ} (hGn : ∀ n, AEMeasurable (Gn n) (μ.restrict (Un n))) (hG : AEMeasurable G (μ.restrict U))
    (hGb : ∀ p ∈ U, ‖G p‖ < 1) (hl : ∀ p ∈ U, Tendsto (fun n => Gn n p) atTop (𝓝 (G p)))
    {yn : ℕ → ℂ} {y : ℂ} (hy : ‖y‖ = 1) (h1 : Tendsto yn atTop (𝓝 y)) :
    Tendsto (fun n => gs ((μ.restrict (Un n)).map (Gn n)) (yn n)) atTop (𝓝 (gs ((μ.restrict U).map G) y)) ∧
      Tendsto (fun n => gb ((μ.restrict (Un n)).map (Gn n)) (yn n)) atTop (𝓝 (gb ((μ.restrict U).map G) y)) := by
  have a1 : Tendsto (fun n => gs ((μ.restrict (Un n)).map (Gn n)) (yn n)) atTop (𝓝 (gs ((μ.restrict U).map G) y)) := by
    refine cen_conv hUn hU hsub hev h0 hGn hG (fun n => mlog _) (mlog _) fun p hp => ?_
    have h2 := rootAt_tendsto hy (hGb p hp) h1 (hl p hp)
    exact ((Complex.continuous_im.tendsto _).comp h2).log (rootAt_pos hy (hGb p hp)).ne'
  refine ⟨a1, cen_conv hUn hU hsub hev h0 hGn hG (fun n => mre _ _) (mre _ _) fun p hp => ?_⟩
  have h2 := rootAt_tendsto hy (hGb p hp) h1 (hl p hp)
  exact ((Real.continuous_exp.tendsto _).comp a1).mul ((Complex.continuous_re.tendsto _).comp h2)

end Gauge
end CriticalFK.P104
