import CriticalFK.P41LatePositive

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P41
open S31

lemma alive_drift_mono {δ a T R : ℝ} (hδ : 0 ≤ δ) :
    brownAlive 0 a T R ⊆ brownAlive δ a T R :=
  fun w hw s hs => (hw s hs).trans_le (rho_drift_mono hδ hs.1 w)

lemma eventually_bad {a v T R : ℝ} (hav : a ≤ v) {w : MoT.HalfPath}
    (hw : w ∈ brownBad 0 a v T R) :
    ∀ᶠ δ in 𝓝[Icc 0 1] (0 : ℝ), w ∈ brownBad δ a v T R := by
  obtain ⟨s, hs, hl⟩ := hw.2
  have hc : Continuous (fun δ : ℝ => brownRho δ a R w s) := by unfold brownRho; fun_prop
  have he : ∀ᶠ δ in 𝓝 (0 : ℝ), brownRho δ a R w s < barrier s :=
    hc.continuousAt (gt_mem_nhds hl)
  filter_upwards [self_mem_nhdsWithin, he.filter_mono nhdsWithin_le_nhds] with δ hδ he
  exact ⟨alive_drift_mono hδ.1 hw.1, s, hs, he⟩

lemma bad_lintegral_zero {a v T R : ℝ} (ha : 0 ≤ a)
    (hv : 2 * a + 2 ≤ v) (hT : v ≤ T) (hR : 0 < R) :
    (∫⁻ w in brownBad 0 a v T R, ENNReal.ofReal (weight 0 (brownRho 0 a R w T)) ∂brownLaw) ≤
      ENNReal.ofReal (2 * dyadicConstant * (1 + R) * v ^ (-1 / 8 : ℝ)) := by
  let d : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hdpos : ∀ n, 0 < d n := fun n => by dsimp [d]; positivity
  have hdmem : ∀ n, d n ∈ Icc (0 : ℝ) 1 := by
    intro n
    refine ⟨(hdpos n).le, ?_⟩
    dsimp [d]
    exact (div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hd : Tendsto d atTop (𝓝[Icc 0 1] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat, Eventually.of_forall hdmem⟩
  let F : ℕ → MoT.HalfPath → ℝ≥0∞ := fun n => (brownBad (d n) a v T R).indicator
    (fun w => ENNReal.ofReal (weight (d n) (brownRho (d n) a R w T)))
  have hF : ∀ n, Measurable (F n) := fun n =>
    (((continuous_weight (d n)).measurable.comp (measurable_rho (d n) a R T)).ennreal_ofReal).indicator
      (measurableSet_bad (d n) a v T R)
  have hav : a ≤ v := by linarith
  have hlim : ∀ w ∈ brownBad 0 a v T R, Tendsto (fun n => F n w) atTop
      (𝓝 (ENNReal.ofReal (weight 0 (brownRho 0 a R w T)))) := by
    intro w hw
    have hwt := ENNReal.tendsto_ofReal ((tendsto_weight_rho (hav.trans hT) w
      (hw.1 T ⟨hav.trans hT, le_rfl⟩).le).comp hd)
    simp only [← weight_zero_drift] at hwt
    apply hwt.congr'
    filter_upwards [hd.eventually (eventually_bad hav hw)] with n hn
    exact (indicator_of_mem hn
      (fun w => ENNReal.ofReal (weight (d n) (brownRho (d n) a R w T)))).symm
  rw [← lintegral_indicator (measurableSet_bad 0 a v T R)]
  calc
    _ ≤ ∫⁻ w, liminf (fun n => F n w) atTop ∂brownLaw := by
      apply lintegral_mono
      intro w
      dsimp only
      by_cases hw : w ∈ brownBad 0 a v T R
      · rw [indicator_of_mem hw, (hlim w hw).liminf_eq]
      · rw [indicator_of_notMem hw]
        exact bot_le
    _ ≤ liminf (fun n => ∫⁻ w, F n w ∂brownLaw) atTop := lintegral_liminf_le hF
    _ ≤ _ := by
      apply liminf_le_of_le (by isBoundedDefault)
      intro b hb
      obtain ⟨n, hn⟩ := hb.exists
      apply hn.trans
      change (∫⁻ w, (brownBad (d n) a v T R).indicator _ w ∂brownLaw) ≤ _
      rw [lintegral_indicator (measurableSet_bad (d n) a v T R)]
      exact bad_lintegral_positive (hdpos n) ha hv hT hR

/-- B2: a drift-uniform late-visit bound, including drift zero. -/
theorem B2_LateVisits_of : S31.B2_LateVisits := by
  refine ⟨2 * dyadicConstant, mul_pos (by norm_num) dyadicConstant_pos, ?_⟩
  intro a ha v hv T hT δ hδ R hR
  have hbound : (∫⁻ w in brownBad δ a v T R,
      ENNReal.ofReal (weight δ (brownRho δ a R w T)) ∂brownLaw) ≤
      ENNReal.ofReal (2 * dyadicConstant * (1 + R) * v ^ (-1 / 8 : ℝ)) := by
    rcases hδ.1.eq_or_lt with rfl | hd
    · exact bad_lintegral_zero ha hv hT hR
    · exact bad_lintegral_positive hd ha hv hT hR
  have hav : a ≤ v := by linarith
  have hD := dyadicConstant_pos
  have hv0 : 0 ≤ v := by linarith
  rw [integral_eq_lintegral_of_nonneg_ae ?_ ?_]
  · exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound).trans_eq
      (ENNReal.toReal_ofReal (by positivity))
  · filter_upwards [ae_restrict_mem (measurableSet_bad δ a v T R)] with w hw
    exact (weight_bounds hδ.1 (hw.1 T ⟨hav.trans hT, le_rfl⟩).le).1
  · exact (integrable_weight_rho δ a R T).aestronglyMeasurable.restrict

end CriticalFK.P41
