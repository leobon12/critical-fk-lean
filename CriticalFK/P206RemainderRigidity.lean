import CriticalFK.P206GaussianBoundary

/-! The arc fixes the real phase of the harmonic remainder, even after
removing two different fields which vanish near its boundary. The Gaussian
assumptions concern the original fields, and survive arbitrary absolutely
continuous changes of their laws. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
namespace CriticalFK.P206
open S10 P205 Lib IGBlueprint.QMarkov

theorem sleeve_phase_rigidity {f : SphereMap} {V : Region}
    (hf : Extended f disc V) {h k : PlaneField}
    (hq : reduceField commonPeriod h = reduceField commonPeriod k)
    {ψ : ℝ → ℝ} (hψ : AngularTest ψ) (hm : (∫ t, ψ t) ≠ 0)
    (b : ℕ → ℝ)
    (hh : Tendsto (fun n => h (transportedSleeve ⊤ f 0 n ψ) - b n) atTop (𝓝 0))
    (hk : Tendsto (fun n => k (transportedSleeve ⊤ f 0 n ψ) - b n) atTop (𝓝 0)) :
    h = k := by
  obtain ⟨j, hj⟩ := N21_2Fin.reduce_eq_iff.mp hq
  have ht := hk.sub hh
  rw [sub_self] at ht
  have he : (fun n => (k (transportedSleeve ⊤ f 0 n ψ) - b n) -
      (h (transportedSleeve ⊤ f 0 n ψ) - b n)) =ᶠ[atTop]
      fun _ => j * commonPeriod * ∫ t, ψ t := by
    filter_upwards [mass_sleeve hf 0 hψ] with n hn
    rw [hj, N25_2Pin.shift_apply, hn]
    ring
  have hz := tendsto_nhds_unique (ht.congr' he) tendsto_const_nhds
  have hj0 : (j : ℝ) * commonPeriod = 0 := (mul_eq_zero.mp hz.symm).resolve_right hm
  rw [hj, hj0]
  apply N25_2Pin.fld_ext
  intro φ
  rw [N25_2Pin.shift_apply, zero_mul, add_zero]

theorem gaussian_remainder_rigidity
    {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    {f : SphereMap} {V : Region} (hf : Extended f disc V)
    {W : Window} (hW : points W = flat V) (hWa : LQGMetric.ZBAdmissible W)
    {c : ℂ → ℝ} (hcl : LocallyIntegrableOn c (points W))
    {H₁ H₂ N₁ N₂ : Ω → PlaneField}
    (hH₁ : AEMeasurable H₁ μ) (hH₂ : AEMeasurable H₂ μ)
    (hl : (μ.map H₁).map (restrictField W) ≪ gffLaw W c)
    (hr : (μ.map H₂).map (restrictField W) ≪ gffLaw W c)
    {O : Window} (hVO : frontier V ⊆ onSphere O)
    (hN : ∀ᵐ x ∂μ, restrictField O (N₁ x) = 0 ∧ restrictField O (N₂ x) = 0)
    (hq : ∀ᵐ x ∂μ, reduceField commonPeriod (H₁ x - N₁ x) =
      reduceField commonPeriod (H₂ x - N₂ x)) :
    ∀ᵐ x ∂μ, H₁ x - N₁ x = H₂ x - N₂ x := by
  obtain ⟨ψ, hψ, hm⟩ := exists_angular
  have hc := chart_of_full_domain hf hW hWa
  have ht := gaussian_sleeve_trace (chart_rotate hc 0) hcl hψ
  have hl' := ae_of_ae_map (Lib.N25_2.measurable_restrictField le_top).aemeasurable
    (hl.ae_le ht)
  have hr' := ae_of_ae_map (Lib.N25_2.measurable_restrictField le_top).aemeasurable
    (hr.ae_le ht)
  have htrace (H : Ω → PlaneField) (hH : AEMeasurable H μ)
      (htH : ∀ᵐ h ∂μ.map H, Tendsto (fun n =>
        restrictField W h (asTest W (N79_1Cmn.pull W (coord f)
          (fun z => sleeveDensity n ψ (cis 0 * z)))) -
        ∫ z, c z * N79_1Cmn.pull W (coord f)
          (fun w => sleeveDensity n ψ (cis 0 * w)) z) atTop (𝓝 0)) :
      ∀ᵐ x ∂μ, Tendsto (fun n => H x (transportedSleeve ⊤ f 0 n ψ) -
        ∫ z, c z * transportedSleeve ⊤ f 0 n ψ z) atTop (𝓝 0) := by
    filter_upwards [ae_of_ae_map hH htH] with x hx
    apply hx.congr'
    have hg := sleeve_good_tests (chart_rotate hc 0) hψ
    simp only [pull_rotate hc.diff] at hg
    filter_upwards [hg] with n hn
    let χ := N79_1Cmn.pull W (coord f) (fun z => sleeveDensity n ψ (cis 0 * z))
    have hco : ⇑(asTest W χ) = χ := asTest_coe hn.1 hn.2.1 hn.2.2
    have htop : ⇑(transportedSleeve ⊤ f 0 n ψ) = χ := by
      rw [transported_as_pull hf hW, neg_zero]
      exact asTest_coe hn.1 hn.2.1 (hn.2.2.trans le_top)
    have he : asTest ⊤ (asTest W χ) = transportedSleeve ⊤ f 0 n ψ := by
      ext z
      rw [N2_3.coe_asTest (asTest W χ) ((asTest W χ).tsupport_subset.trans le_top),
        hco, htop]
    change restrictField W (H x) (asTest W χ) - ∫ z, c z * χ z = _
    rw [N2_3R.restrictField_apply le_top, he, htop]
  simp only [pull_rotate hc.diff] at hl' hr'
  filter_upwards [htrace H₁ hH₁ hl', htrace H₂ hH₂ hr', hN, hq] with x hx hy hn hxy
  apply sleeve_phase_rigidity hf hxy hψ hm
    (fun n => ∫ z, c z * transportedSleeve ⊤ f 0 n ψ z)
  · apply hx.congr'
    filter_upwards [sleeve_zero_of_restrict hf hVO hn.1 0 hψ] with n hz
    change _ = (H₁ x _ - N₁ x _) - _
    rw [hz, sub_zero]
  · apply hy.congr'
    filter_upwards [sleeve_zero_of_restrict hf hVO hn.2 0 hψ] with n hz
    change _ = (H₂ x _ - N₂ x _) - _
    rw [hz, sub_zero]

end CriticalFK.P206
