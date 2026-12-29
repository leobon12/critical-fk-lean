import CriticalFK.P47Compactification
import CriticalFK.P47Moments
import CriticalFK.P44Tilt

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P47
open S01

theorem total_convergence (h : CompactifiedConvergence shapeLaw (𝓝[<] 2)
    (fun γ => shapeMeasure γ (drift γ)) criticalCylinderMeasure) :
    TendstoInMeasure shapeLaw (fun γ ω => (L_gamma γ ω).toReal) (𝓝[<] 2)
      (fun ω => (criticalTotal ω).toReal) := by
  have H := h.2.2.2 (ContinuousMap.const ST2.Sphere (1 : ℝ))
  simpa only [ContinuousMap.const_apply, integral_const, smul_eq_mul, mul_one,
    measureReal_def, L_gamma, criticalTotal] using H

theorem tiltPower_tendsto : Tendsto tiltPower (𝓝[<] (2 : ℝ)) (𝓝 0) := by
  change Tendsto (fun γ => 2 * drift γ / γ) (𝓝[<] 2) (𝓝 0)
  convert (drift_tendsto.const_mul (2 : ℝ)).div
    (show Tendsto (fun γ : ℝ => γ) (𝓝[<] 2) (𝓝 2) from nhdsWithin_le_nhds)
    (by norm_num : (2 : ℝ) ≠ 0) using 1 <;> first | rfl | norm_num

theorem tiltWeight_ofReal {γ : ℝ}
    (hγ : ∀ᵐ ω ∂shapeLaw, positiveFinite (L_gamma γ ω)) :
    (fun ω => ENNReal.ofReal ((L_gamma γ ω).toReal ^ tiltPower γ)) =ᵐ[shapeLaw]
      tiltWeight γ := by
  filter_upwards [hγ] with ω hω
  rw [ENNReal.toReal_rpow, ENNReal.ofReal_toReal
    (ENNReal.rpow_ne_top_of_ne_zero hω.1.ne' hω.2.ne)]
  rfl

theorem tiltedShapeLaw_eq_powerBias {γ : ℝ}
    (hγ : ∀ᵐ ω ∂shapeLaw, positiveFinite (L_gamma γ ω)) :
    tiltedShapeLaw γ = powerBias shapeLaw (fun ω => (L_gamma γ ω).toReal) (tiltPower γ) := by
  have he := tiltWeight_ofReal hγ
  have hn : tiltNormalizer γ = ∫⁻ ω,
      ENNReal.ofReal ((L_gamma γ ω).toReal ^ tiltPower γ) ∂shapeLaw :=
    (lintegral_congr_ae he).symm
  unfold tiltedShapeLaw tiltDensity powerBias
  rw [hn]
  exact withDensity_congr_ae (he.symm.mono fun _ h => congrArg (fun x => x / _) h)

theorem tiltNormalizer_toReal {γ : ℝ}
    (hγ : ∀ᵐ ω ∂shapeLaw, positiveFinite (L_gamma γ ω))
    (hi : Integrable (fun ω => (L_gamma γ ω).toReal ^ tiltPower γ) shapeLaw) :
    (tiltNormalizer γ).toReal = ∫ ω, (L_gamma γ ω).toReal ^ tiltPower γ ∂shapeLaw := by
  have hp : ∀ ω, 0 ≤ (L_gamma γ ω).toReal ^ tiltPower γ :=
    fun ω => Real.rpow_nonneg ENNReal.toReal_nonneg _
  have he := lintegral_congr_ae (tiltWeight_ofReal hγ)
  change _ = tiltNormalizer γ at he
  rw [← he, ← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hp),
    ENNReal.toReal_ofReal (integral_nonneg hp)]

theorem tilt_sequence (hT : S01.U2_3_Tilt) {γ : ℕ → ℝ}
    (hγ : Tendsto γ atTop (𝓝[<] 2)) (hv : ∀ n, γ n ∈ Ioo (3 / 2 : ℝ) 2)
    (hp : ∀ n, ∀ᵐ ω ∂shapeLaw, positiveFinite (L_gamma (γ n) ω))
    (hcrit : ∀ᵐ ω ∂shapeLaw, positiveFinite (criticalTotal ω))
    (hlim : TendstoInMeasure shapeLaw (fun γ ω => (L_gamma γ ω).toReal) (𝓝[<] 2)
      (fun ω => (criticalTotal ω).toReal))
    {s C : ℝ} (hs : 0 < s) (hM : ∀ n, Moment shapeLaw s (L_gamma (γ n)) ≤ ENNReal.ofReal C) :
    Tendsto (fun n => ∫ ω, |(tiltWeight (γ n) ω).toReal - 1| ∂shapeLaw) atTop (𝓝 0) ∧
    Tendsto (fun n => ∫ ω, |(tiltDensity (γ n) ω).toReal - 1| ∂shapeLaw) atTop (𝓝 0) ∧
    Tendsto (fun n => variationDistance (tiltedShapeLaw (γ n)) shapeLaw) atTop (𝓝 0) := by
  have hX n : Measurable (fun ω => (L_gamma (γ n) ω).toReal) ∧
      ∀ᵐ ω ∂shapeLaw, 0 < (L_gamma (γ n) ω).toReal :=
    ⟨(measurable_L_gamma _).ennreal_toReal,
      (hp n).mono fun _ h => ENNReal.toReal_pos h.1.ne' h.2.ne⟩
  have hY : ∀ᵐ ω ∂shapeLaw, 0 < (criticalTotal ω).toReal :=
    hcrit.mono fun _ h => ENNReal.toReal_pos h.1.ne' h.2.ne
  have hpn n : 0 ≤ tiltPower (γ n) :=
    div_nonneg (mul_nonneg (by norm_num) (P44.drift_mem_unit (hv n)).1)
      (by linarith [(hv n).1])
  have hm : ∀ n, (∫⁻ ω, ENNReal.ofReal ((L_gamma (γ n) ω).toReal ^ s) ∂shapeLaw) ≤
      ENNReal.ofReal C := fun n => (lintegral_mono fun ω => by
        rw [ENNReal.toReal_rpow]
        exact ENNReal.ofReal_toReal_le).trans (hM n)
  have H := hT ShapeSample shapeLaw inferInstance
    (fun n ω => (L_gamma (γ n) ω).toReal) (fun ω => (criticalTotal ω).toReal)
    (fun n => tiltPower (γ n)) hX
    (measurable_criticalTotal measurable_lateralCritical).ennreal_toReal hY
    (hlim.comp hγ) hpn (tiltPower_tendsto.comp hγ)
    ⟨s, hs, ENNReal.ofReal C, ENNReal.ofReal_lt_top, hm⟩
  refine ⟨?_, ?_, ?_⟩
  · simpa only [tiltWeight, ← ENNReal.toReal_rpow] using H.1
  · apply H.2.2.1.congr'
    filter_upwards [H.2.1] with n hn
    apply integral_congr_ae
    exact ae_of_all _ fun ω => by
      simp only [tiltDensity, ENNReal.toReal_div, tiltWeight, ← ENNReal.toReal_rpow,
        tiltNormalizer_toReal (hp n) hn.1]
  · simpa only [tiltedShapeLaw_eq_powerBias (hp _)] using H.2.2.2

theorem tendsto_nearTwo_of_valid_sequences {A : Type} [TopologicalSpace A]
    {F : ℝ → Prop} (hF : ∀ᶠ γ in 𝓝[<] (2 : ℝ), F γ)
    {f : ℝ → A} {x : A}
    (H : ∀ γ : ℕ → ℝ, Tendsto γ atTop (𝓝[<] 2) → (∀ n, F (γ n)) →
      Tendsto (fun n => f (γ n)) atTop (𝓝 x)) : Tendsto f (𝓝[<] 2) (𝓝 x) := by
  apply Filter.tendsto_iff_seq_tendsto.2
  intro γ hγ
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hγ.eventually hF)
  have ht : StrictMono (fun n : ℕ => n + N) := fun i j hij => Nat.add_lt_add_right hij N
  exact (tendsto_add_atTop_iff_nat N).1
    (H (fun n => γ (n + N)) (hγ.comp ht.tendsto_atTop) (fun n => hN _ (Nat.le_add_left N n)))

theorem tilt_convergence (hT : S01.U2_3_Tilt)
    (hp : NearTwo (fun γ => ∀ᵐ ω ∂shapeLaw, positiveFinite (L_gamma γ ω)))
    (hcrit : ∀ᵐ ω ∂shapeLaw, positiveFinite (criticalTotal ω))
    (hlim : TendstoInMeasure shapeLaw (fun γ ω => (L_gamma γ ω).toReal) (𝓝[<] 2)
      (fun ω => (criticalTotal ω).toReal))
    (hM : ∃ s ∈ Ioo (0 : ℝ) 1, ∃ C > 0,
      NearTwo (fun γ => Moment shapeLaw s (L_gamma γ) ≤ ENNReal.ofReal C)) :
    Tendsto (fun γ => ∫ ω, |(tiltWeight γ ω).toReal - 1| ∂shapeLaw) (𝓝[<] 2) (𝓝 0) ∧
    Tendsto (fun γ => ∫ ω, |(tiltDensity γ ω).toReal - 1| ∂shapeLaw) (𝓝[<] 2) (𝓝 0) ∧
    Tendsto (fun γ => variationDistance (tiltedShapeLaw γ) shapeLaw) (𝓝[<] 2) (𝓝 0) := by
  obtain ⟨s, hs, C, hC, hM⟩ := hM
  let F := fun γ => γ ∈ Ioo (3 / 2 : ℝ) 2 ∧
    (∀ᵐ ω ∂shapeLaw, positiveFinite (L_gamma γ ω)) ∧
    Moment shapeLaw s (L_gamma γ) ≤ ENNReal.ofReal C
  have hF : ∀ᶠ γ in 𝓝[<] (2 : ℝ), F γ := by
    filter_upwards [nearTwo_eventually, nearTwo_to_eventually hp, nearTwo_to_eventually hM,
      eventually_nhdsWithin_of_eventually_nhds
        (eventually_gt_nhds (by norm_num : (3 / 2 : ℝ) < 2))] with γ hv hp hm hγ
    exact ⟨⟨hγ, hv.2⟩, hp, hm⟩
  constructor
  · apply tendsto_nearTwo_of_valid_sequences hF
    intro γ hγ hv
    exact (tilt_sequence hT hγ (fun n => (hv n).1) (fun n => (hv n).2.1)
      hcrit hlim hs.1 (fun n => (hv n).2.2)).1
  constructor
  · apply tendsto_nearTwo_of_valid_sequences hF
    intro γ hγ hv
    exact (tilt_sequence hT hγ (fun n => (hv n).1) (fun n => (hv n).2.1)
      hcrit hlim hs.1 (fun n => (hv n).2.2)).2.1
  · apply tendsto_nearTwo_of_valid_sequences hF
    intro γ hγ hv
    exact (tilt_sequence hT hγ (fun n => (hv n).1) (fun n => (hv n).2.1)
      hcrit hlim hs.1 (fun n => (hv n).2.2)).2.2

end CriticalFK.P47
