import CriticalFK.P1019Plan
import CriticalFK.P1020Extremal

/-! P1186, part 1: conditional characters of a window field, on all tests
and all events of a record, give the conditional law of its half-plane chart. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric IGBlueprint TopologicalSpace
open SupercriticalConformalCovariance (IsConformalBijection confPushTest)
open SupercriticalConformalCovariance.ZBConformal
open InteractingSLE (hittingSigma)
open LQGMetric (measurable_distOn_iff measurable_distOn_apply)
open scoped ENNReal Classical
namespace CriticalFK.P1186
open S10 P25

variable {φ : ℂ → ℂ} {U : Window} (hφ : IsConformalBijection φ (points hWin) (points U))
variable {Ω : Type} {𝓛 𝓙 𝓖 𝓐 𝓑 : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω}

theorem greenCov_chart (T : Set ℂ) (hT : IsClosed T) (ψ : HTest) :
    greenCov (points U \ T) (confPushTest hφ ψ) (confPushTest hφ ψ) =
      greenCov (H \ setH φ T) ψ ψ :=
  Lib.N4_1.greenCov_subdomain_transport hφ sdiff_subset (setH_open hφ hT).2
    (U.isOpen.sdiff hT) (setH_image hφ _) ψ ψ

theorem condLaw_of_characters [IsProbabilityMeasure P] (hle : 𝓛 ≤ mΩ)
    {X : Ω → Fld U} (hX : Measurable X) {c : ℝ} {g : Ω → HField} (hg : Measurable[𝓛] g)
    {T : Ω → Set ℂ} (hT : ∀ ω, IsClosed (T ω))
    (hA : Measurable[𝓛, hittingSigma] fun ω => setH φ (T ω))
    (hc : ∀ E, MeasurableSet[𝓛] E → ∀ ψ : HTest,
      ∫ ω in E, cis (X ω (confPushTest hφ ψ)) ∂P =
        ∫ ω in E, charGaussian ((∫ z, c * confPushTest hφ ψ z) + g ω ψ)
          (greenCov (points U \ T ω) (confPushTest hφ ψ) (confPushTest hφ ψ)) ∂P) :
    InteractingSLE.IsCondZeroBoundaryGFF P 𝓛 (fun ω => H \ setH φ (T ω))
      fun ω => fieldH hφ c (X ω) - g ω := by
  intro ψ
  set θ := confPushTest hφ ψ with hθ
  have hgm : Measurable[𝓛] fun ω => g ω ψ := (measurable_distOn_apply ψ).comp hg
  have hvm : Measurable[𝓛] fun ω => greenCov (H \ setH φ (T ω)) ψ ψ := by
    let _ : MeasurableSpace Ω := 𝓛
    exact InteractingSLE.LocalExt.measurable_zeroGFFTestCov_compl_random hA
      (fun ω => setH_open hφ (hT ω)) (fun _ => measurable_const) fun _ => measurable_const
  have hv0 : ∀ ω, 0 ≤ greenCov (H \ setH φ (T ω)) ψ ψ := fun ω =>
    InteractingSLE.LocalSets.zeroGFFTestCov_self_nonneg (setH_open hφ (hT ω)).2 sdiff_subset ψ
  have hcm : Measurable fun S : Fld U => cis (S θ) :=
    Lib.N27_1Fin.cis_cont.measurable.comp (measurable_distOn_apply θ)
  have hcc : Continuous fun q : ℝ × ℝ => charGaussian q.1 q.2 := by unfold charGaussian; fun_prop
  have hcis : ∀ u : ℝ, ‖cis u‖ ≤ 1 := fun u => (Complex.norm_exp_ofReal_mul_I u).le
  have hfm : Measurable[𝓛] fun ω => charGaussian ((∫ z, c * θ z) + g ω ψ)
      (greenCov (H \ setH φ (T ω)) ψ ψ) :=
    hcc.measurable.comp ((hgm.const_add _).prodMk hvm)
  have hi : ∀ {f : Ω → ℂ}, Measurable f → (∀ ω, ‖f ω‖ ≤ 1) → Integrable f P := fun hf hb =>
    (integrable_const (1 : ℝ)).mono' hf.aestronglyMeasurable (ae_of_all _ hb)
  have hXi : Integrable (fun ω => cis (X ω θ)) P := hi (hcm.comp hX) fun ω => hcis _
  have h1 : P[fun ω => cis (X ω θ) | 𝓛] =ᵐ[P] fun ω =>
      charGaussian ((∫ z, c * θ z) + g ω ψ) (greenCov (H \ setH φ (T ω)) ψ ψ) := by
    refine (ae_eq_condExp_of_forall_setIntegral_eq hle hXi
      (fun s _ _ => (hi (hfm.mono hle le_rfl) fun ω =>
        P202.norm_charGaussian_le _ (hv0 ω)).integrableOn) ?_
      (by exact hfm.aestronglyMeasurable)).symm
    intro E hE _
    rw [hc E hE ψ]
    simp only [hθ, greenCov_chart hφ _ (hT _)]
  set W : Ω → ℂ := fun ω => cis (-((∫ z, c * θ z) + g ω ψ)) with hW
  have hWm : Measurable[𝓛] W :=
    Lib.N27_1Fin.cis_cont.measurable.comp (hgm.const_add _).neg
  have h2 := condExp_stronglyMeasurable_bilin_of_bound (ContinuousLinearMap.mul ℝ ℂ) hle
    hWm.stronglyMeasurable hXi 1 (ae_of_all P fun ω => hcis _)
  have e : (fun ω => Complex.exp (Complex.I *
      (((fieldH hφ c (X ω) - g ω) ψ : ℝ) : ℂ))) = fun ω => W ω * cis (X ω θ) := by
    funext ω
    rw [show (fieldH hφ c (X ω) - g ω) ψ = fieldH hφ c (X ω) ψ - g ω ψ from rfl, fieldH_apply]
    simp only [hW, cis]
    rw [← Complex.exp_add]
    congr 1; push_cast; ring
  rw [e]
  refine h2.trans ?_
  filter_upwards [h1] with ω h3
  rw [h3]
  show W ω * charGaussian _ _ = _
  rw [hW]
  simp only [cis, charGaussian]
  rw [← Complex.exp_add, Complex.ofReal_exp]
  congr 1; push_cast; ring

/-- On `G` the record is `𝓙`; off `G` everything is revealed. -/
@[reducible] def revealOff (𝓙 : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] (G : Set Ω)
    (hG : MeasurableSet[𝓙] G) :
    MeasurableSpace Ω where
  MeasurableSet' E := MeasurableSet[mΩ] E ∧ MeasurableSet[𝓙] (E ∩ G)
  measurableSet_empty := ⟨MeasurableSet.empty, by
    rw [empty_inter]; exact @MeasurableSet.empty Ω 𝓙⟩
  measurableSet_compl E h := ⟨h.1.compl, by
    have e : Eᶜ ∩ G = G \ (E ∩ G) := by ext x; simp; tauto
    rw [e]; exact @MeasurableSet.diff Ω 𝓙 _ _ hG h.2⟩
  measurableSet_iUnion f h := ⟨MeasurableSet.iUnion fun i => (h i).1, by
    rw [iUnion_inter]; exact @MeasurableSet.iUnion Ω ℕ 𝓙 _ _ fun i => (h i).2⟩

theorem revealOff_le {G : Set Ω} (hG : MeasurableSet[𝓙] G) :
    revealOff 𝓙 G hG ≤ mΩ := fun _ h => h.1

theorem revealOff_self (hJ : 𝓙 ≤ mΩ) {G : Set Ω}
    (hG : MeasurableSet[𝓙] G) : MeasurableSet[revealOff 𝓙 G hG] G :=
  ⟨hJ _ hG, by rw [inter_self]; exact hG⟩

theorem measurable_revealOff (hJ : 𝓙 ≤ mΩ) {G : Set Ω}
    (hG : MeasurableSet[𝓙] G) {β : Type} [mβ : MeasurableSpace β] {f k : Ω → β}
    (hf : Measurable[𝓙] f) (hk : Measurable[mΩ] k) :
    Measurable[revealOff 𝓙 G hG] fun ω => if ω ∈ G then f ω else k ω := by
  intro s hs
  refine ⟨Measurable.ite (hJ _ hG) (hf.mono hJ le_rfl) hk hs, ?_⟩
  have e : ((fun ω => if ω ∈ G then f ω else k ω) ⁻¹' s) ∩ G = f ⁻¹' s ∩ G := by
    ext ω; by_cases h : ω ∈ G <;> simp [h]
  rw [e]; exact @MeasurableSet.inter Ω 𝓙 _ _ (hf hs) hG

/-- A record which reads only the field is conditionally independent, given the field,
of every record. -/
theorem condIndepEv_of_le [IsProbabilityMeasure P] (hG : 𝓖 ≤ mΩ)
    (hA : 𝓐 ≤ 𝓖) (hB : 𝓑 ≤ mΩ) : LQGMetric.CondIndepEv 𝓖 𝓐 𝓑 P := by
  refine LQGMetric.condIndepEv_of_condExp_sup_eq hG (hA.trans hG) hB fun a ha => ?_
  have hi : Integrable (a.indicator fun _ => (1 : ℝ)) P :=
    LQGMetric.integrable_indOne (hG _ (hA _ ha))
  have hs : StronglyMeasurable[𝓖] (a.indicator fun _ => (1 : ℝ)) :=
    stronglyMeasurable_const.indicator (hA _ ha)
  rw [condExp_of_stronglyMeasurable hG hs hi,
    condExp_of_stronglyMeasurable (sup_le hB hG) (hs.mono le_sup_right) hi]

omit mΩ in
/-- The chart loses nothing of the field. -/
theorem comap_field_le (c : ℝ) (X : Ω → Fld U) :
    MeasurableSpace.comap X inferInstance ≤
      MeasurableSpace.comap (fun ω => fieldH hφ c (X ω)) inferInstance := by
  refine measurable_iff_comap_le.1 ?_
  let _ : MeasurableSpace Ω := MeasurableSpace.comap (fun ω => fieldH hφ c (X ω)) inferInstance
  refine measurable_distOn_iff.2 fun θ => ?_
  obtain ⟨ψ, hψ⟩ : ∃ ψ : HTest, confPushTest hφ ψ = θ := by
    exact ⟨_, SupercriticalConformalCovariance.BiLip.PortRev.confPushTest_inverse_right hφ θ⟩
  have e : (fun ω => X ω θ) = fun ω => fieldH hφ c (X ω) ψ + ∫ z, c * θ z := by
    funext ω; rw [fieldH_apply, hψ]; ring
  rw [e]
  exact ((measurable_distOn_apply ψ).comp (comap_measurable _)).add_const _

end CriticalFK.P1186
