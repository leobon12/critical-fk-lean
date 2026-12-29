import CriticalFK.P1072Exhaustion

/-! Passing finite interior characters to the exact record. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1072
open S10 P801

section
variable {Ω : Type} {J : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {U : Window} {G : Set Ω}
    {h : Ω → Fld U} {W : Ω → Window}

theorem cis_integrable (hh : Measurable h) (φ : Test U) :
    Integrable (fun ω => cis (h ω φ)) P := by
  apply Integrable.of_bound
    ((IGBlueprint.Lib.N27_1Fin.cis_cont.measurable.comp
      ((LQGMetric.measurable_distOn_apply φ).comp hh)).aestronglyMeasurable) 1
  exact ae_of_all _ fun ω => (IGBlueprint.Lib.N27_1Fin.norm_cis_one _).le

/-- Set-integral identities on the success event characterize the scalar
conditional expectation for the original measure. -/
theorem scalarCharacters_of_integrals (hU : Bornology.IsBounded (points U))
    (hJ : J ≤ mΩ) (hh : Measurable h) (hG : MeasurableSet[J] G)
    (hW : Measurable[J] W) (hsub : ∀ᵐ ω ∂P.restrict G, W ω ≤ U)
    (hi : ∀ E : Set Ω, MeasurableSet[J] E → E ⊆ G → ∀ φ : Test U,
      (∫ ω in E, cis (h ω φ) ∂P) =
        ∫ ω in E, charGaussian (P[fun ω => h ω φ | J] ω)
          (greenCov (points (W ω)) φ φ) ∂P) :
    ScalarCharacters J P U G h W := by
  intro φ
  let F : Ω → ℂ := fun ω => charGaussian (P[fun ω => h ω φ | J] ω)
    (greenCov (points (W ω ⊓ U)) φ φ)
  have hFm : StronglyMeasurable[J] F :=
    (P201.charG_cont.measurable.comp
      (stronglyMeasurable_condExp.measurable.prodMk
        ((P201.meas_gv hU φ).comp hW))).stronglyMeasurable
  have hFi : Integrable F P := Integrable.of_bound
    (hFm.mono hJ).aestronglyMeasurable 1
    (ae_of_all _ fun ω => P201.norm_charG (P201.gv_nonneg hU inf_le_right φ))
  have hFe : F =ᵐ[P.restrict G] fun ω => charGaussian
      (P[fun ω => h ω φ | J] ω) (greenCov (points (W ω)) φ φ) := by
    filter_upwards [hsub] with ω hω
    simp only [F, inf_eq_left.2 hω]
  have hc : P[fun ω => cis (h ω φ) | J] =ᵐ[P.restrict G] F := by
    apply ae_eq_of_forall_setIntegral_eq_of_sigmaFinite' hJ
      (fun _ _ _ => integrable_condExp.restrict.restrict)
      (fun _ _ _ => hFi.restrict.restrict)
    · intro E hE _
      rw [Measure.restrict_restrict (hJ _ hE)]
      rw [setIntegral_condExp hJ (cis_integrable hh φ) (hE.inter hG)]
      rw [hi (E ∩ G) (hE.inter hG) inter_subset_right φ]
      exact (integral_congr_ae
        (ae_mono (Measure.restrict_mono inter_subset_right le_rfl) hFe)).symm
    · exact stronglyMeasurable_condExp.aestronglyMeasurable
    · exact hFm.aestronglyMeasurable
  exact hc.trans hFe

/-- All full ambient tests pass through the exhaustion. The only convergence
input concerns real conditional first moments; variance convergence is proved. -/
theorem scalarCharacters_of_stages (hU : Bornology.IsBounded (points U))
    (hJ : J ≤ mΩ) (hh : Measurable h) (hG : MeasurableSet[J] G)
    (hW : Measurable[J] W) (hsub : ∀ᵐ ω ∂P.restrict G, W ω ≤ U)
    (hc : ∀ n, ScalarCharacters (stageRecord J U G h W n) P U G h
      (stageWindow G W n))
    (hm : ∀ φ : Test U, ∃ ns : ℕ → ℕ, StrictMono ns ∧
      ∀ᵐ ω ∂P.restrict G,
        Tendsto (fun n => P[fun ω => h ω φ | stageRecord J U G h W (ns n)] ω)
          atTop (𝓝 (P[fun ω => h ω φ | J] ω))) :
    ScalarCharacters J P U G h W := by
  apply scalarCharacters_of_integrals hU hJ hh hG hW hsub
  intro E hE hEG φ
  obtain ⟨ns, hns, hm⟩ := hm φ
  have hle : P.restrict E ≤ P.restrict G := Measure.restrict_mono hEG le_rfl
  have hJn (n : ℕ) := stageRecord_le hJ hh hG hW n
  let F : ℕ → Ω → ℂ := fun n ω => charGaussian
    (P[fun ω => h ω φ | stageRecord J U G h W (ns n)] ω)
    (greenCov (points (stageWindow G W (ns n) ω)) φ φ)
  have hFm (n : ℕ) : AEStronglyMeasurable (F n) (P.restrict E) :=
    ((stronglyMeasurable_condExp.mono (hJn (ns n))).aestronglyMeasurable.restrict).congr
      (ae_mono hle (hc (ns n) φ))
  have hFn (n : ℕ) : ∀ᵐ ω ∂P.restrict E, ‖F n ω‖ ≤ 1 := by
    filter_upwards [ae_mono hle hsub, ae_restrict_mem (hJ _ hE)] with ω hω hωE
    apply P201.norm_charG
    apply P201.gv_nonneg hU
    simpa only [stageWindow, ite_eq_left (hEG hωE)] using
      (finiteApprox_le (ns n) (W ω)).trans hω
  have hlim : ∀ᵐ ω ∂P.restrict E,
      Tendsto (fun n => F n ω) atTop (𝓝 (charGaussian
        (P[fun ω => h ω φ | J] ω) (greenCov (points (W ω)) φ φ))) := by
    filter_upwards [ae_mono hle hsub, ae_mono hle hm,
      ae_restrict_mem (hJ _ hE)] with ω hω hm hωE
    have hv := (finiteApprox_green hU hω φ).comp hns.tendsto_atTop
    have hv' : Tendsto (fun n => greenCov (points (stageWindow G W (ns n) ω)) φ φ)
        atTop (𝓝 (greenCov (points (W ω)) φ φ)) := by
      simpa only [stageWindow, ite_eq_left (hEG hωE), Function.comp_def] using hv
    exact (P201.charG_cont.tendsto _).comp (hm.prodMk_nhds hv')
  have ht := tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
    hFm (integrable_const _) hFn hlim
  have he (n : ℕ) : (∫ ω in E, cis (h ω φ) ∂P) = ∫ ω in E, F n ω ∂P := by
    rw [← setIntegral_condExp (hJn (ns n)) (cis_integrable hh φ)
      (show MeasurableSet[stageRecord J U G h W (ns n)] E from
        (show J ≤ stageRecord J U G h W (ns n) from le_sup_left) _ hE)]
    exact integral_congr_ae (ae_mono hle (hc (ns n) φ))
  exact tendsto_nhds_unique tendsto_const_nhds (ht.congr fun n => (he n).symm)

end
end CriticalFK.P1072
