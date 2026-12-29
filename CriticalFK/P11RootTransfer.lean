import MoT.Pf.S23_I1ra

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc
open scoped ENNReal NNReal Classical
namespace CriticalFK.P11
open MoT.Pf.S23_I1r MoT.Pf.S17_N4 MoT.S17 MoT.Pf.S17_N17_3b MoT.Pf.S17_N17_3

attribute [local irreducible] MoT.chg IGBlueprint.pullAdd IGBlueprint.regular nrm

/-- Rooting transfers any almost-sure field property stable under continuous
additions and invertible plane charts to the ordinary logarithmic insertion. -/
theorem rooted_property {γ : ℝ} (hγ : γ ∈ Ioo 0 2) (P : PlaneField → Prop)
    (hadd : ∀ {h}, P h → ∀ {u : ℂ → ℝ}, Continuous u → P (h + regular ⊤ u))
    (hchart : ∀ {h}, P h → ∀ {τ σ : ℂ → ℂ}, Conf τ ⊤ ⊤ → Continuous σ →
      (∀ z, σ (τ z) = z) → (∀ z, τ (σ z) = z) → P (chg γ ⊤ τ h))
    (hbase : ∀ᵐ k ∂(gaussField ⊤ K).map nrm, P k) :
    ∃ S : Set PlaneField, MeasurableSet S ∧ (gaussField ⊤ K : Measure PlaneField) Sᶜ = 0 ∧
      ∀ G ∈ S, P (G + regular ⊤ (fun z => -γ * Real.log ‖z‖)) := by
  set μ : Measure (Fld (⊤ : Window)) := gaussField ⊤ K with hμ
  have := isGauss_K.1
  rw [← hμ] at this
  set ν : Measure PlaneField := μ.map nrm with hν
  have hrule : ∀ᵐ k ∂ν, P k := hbase
  set M : Set (Fld (⊤ : Window)) := toMeasurable ν {k | ¬P k} with hM
  have hMm : MeasurableSet M := measurableSet_toMeasurable _ _
  have hM0 : ν M = 0 := by rw [hM, measure_toMeasurable]; exact ae_iff.1 hrule
  have hMr : ∀ k ∉ M, P k := fun k hk => by
    by_contra h
    exact hk (subset_toMeasurable _ _ h)
  have hG : ∀ᵐ G ∂μ, nrm G ∉ M :=
    ae_of_ae_map measurable_nrm.aemeasurable (measure_eq_zero_iff_ae_notMem.1 hM0)
  set lp : ℂ → ℝ := fun w => γ * logPl w with hlp
  have hlpc : Continuous lp := continuous_lp.const_mul γ
  set F : Fld (⊤ : Window) × ℂ → ℝ≥0∞ := fun p => M.indicator 1 (nrm (p.1 + regular ⊤ lp)) with hF
  have hFm : Measurable F :=
    (measurable_one.indicator hMm).comp (measurable_nrm.comp
      ((IGBlueprint.Lib.N25_2.measurable_add_fld _).comp measurable_fst))
  have hroot := n17_4 γ hγ F hFm
  have hleft : (∫⁻ c : ℝ, ENNReal.ofReal (Real.exp (-γ * c)) *
      ∫⁻ G, ∫⁻ z, F (G + regular ⊤ (fun w => c - γ * Real.log (max ‖w‖ 1)), z)
        ∂qArea γ (G + regular ⊤ (fun w => c - γ * Real.log (max ‖w‖ 1))) ∂μ) = 0 := by
    refine lintegral_eq_zero_of_ae_eq_zero (ae_of_all _ fun c => ?_)
    have h0 : (∫⁻ G, ∫⁻ z, F (G + regular ⊤ (fun w => c - γ * Real.log (max ‖w‖ 1)), z)
        ∂qArea γ (G + regular ⊤ (fun w => c - γ * Real.log (max ‖w‖ 1))) ∂μ) = 0 := by
      refine lintegral_eq_zero_of_ae_eq_zero ?_
      filter_upwards [hG] with G hGM
      have e : G + regular ⊤ (fun w => c - γ * Real.log (max ‖w‖ 1)) + regular ⊤ lp = shift G c := by
        have h1 : Continuous fun w : ℂ => c - γ * Real.log (max ‖w‖ 1) :=
          continuous_const.sub (continuous_lp.const_mul γ)
        have h2 : (fun w : ℂ => (c - γ * Real.log (max ‖w‖ 1)) + lp w) = fun _ => c := by
          funext w; simp only [lp, logPl]; ring
        rw [add_assoc, ← regular_add h1.locallyIntegrable hlpc.locallyIntegrable, h2]
        rfl
      have e2 : ∀ z, F (G + regular ⊤ (fun w => c - γ * Real.log (max ‖w‖ 1)), z) = 0 := fun z => by
        simp only [F, e, nrm_shift, indicator_of_notMem hGM]
      simp [e2]
    simp only [h0, mul_zero, Pi.zero_apply]
  have eμ : gaussField ⊤ (S03F1.pinKer S03F1.kerC S03F1.circ) = μ := rfl
  rw [eμ, hleft] at hroot
  -- the model side
  set f : ℂ → ℝ≥0∞ := fun z =>
    ∫⁻ h, M.indicator 1 (nrm (chg γ ⊤ (fun w => w - z) h + regular ⊤ lp)) ∂modelC γ with hf
  have hjoint : Measurable fun p : ℂ × Fld (⊤ : Window) =>
      M.indicator (1 : Fld (⊤ : Window) → ℝ≥0∞) (nrm (chg γ ⊤ (fun w => w - p.1) p.2 + regular ⊤ lp)) :=
    (measurable_one.indicator hMm).comp (measurable_nrm.comp
      ((IGBlueprint.Lib.N25_2.measurable_add_fld _).comp (meas_translate γ)))
  have hmodel : modelC γ = μ.map fun G => G + regular ⊤ (fun z => -γ * Real.log ‖z‖) := rfl
  have hsf : SFinite (modelC γ) := by rw [hmodel]; infer_instance
  have hfm : Measurable f := hjoint.lintegral_prod_right'
  have hinv : ∀ (z : ℂ) (c : ℝ) (h : Fld (⊤ : Window)),
      F (chg γ ⊤ (fun w => w - z) (shift h c), z) =
        M.indicator 1 (nrm (chg γ ⊤ (fun w => w - z) h + regular ⊤ lp)) := by
    intro z c h
    have e : chg γ ⊤ (fun w => w - z) (shift h c) + regular ⊤ lp =
        shift (chg γ ⊤ (fun w => w - z) h + regular ⊤ lp) c := by
      have h1 : chg γ ⊤ (fun w => w - z) (shift h c) = shift (chg γ ⊤ (fun w => w - z) h) c := by
        refine IGBlueprint.Lib.N25_2.fld_ext fun φ => ?_
        have hcr : Continuous (corr γ fun w => w - z) := continuousOn_univ.1 ((conf_sub z).corr_cont γ)
        obtain ⟨ψ, h1, -, h3⟩ := pairing (U := ⊤) (V := ⊤) (conf_sub z).diff (conf_sub z).inj
          (conf_sub z).maps hcr.continuousOn hcr.continuousOn φ
        rw [shift_apply]
        unfold chg
        rw [h1, h1, shift_apply]
        have h4 : c * ∫ x, ψ x = c * ∫ x, φ x := by
          have := h3 fun _ => c
          rwa [integral_const_mul, integral_const_mul] at this
        rw [h4]; ring
      rw [h1]
      unfold shift
      abel
    simp only [F, e, nrm_shift]
  have hright : ∫⁻ z : ℂ, f z * ∞ = 0 := by
    rw [hroot]
    refine lintegral_congr fun z => ?_
    simp only [hinv]
    rw [lintegral_const, Real.volume_univ]
  have hae : ∀ᵐ z : ℂ, f z = 0 := by
    filter_upwards [(lintegral_eq_zero_iff (hfm.mul_const _)).1 hright] with z hz
    simpa using hz
  obtain ⟨z, hz⟩ := hae.exists
  -- one point is enough
  set T : Fld (⊤ : Window) → Fld (⊤ : Window) := fun G =>
    nrm (chg γ ⊤ (fun w => w - z) (G + regular ⊤ (fun z => -γ * Real.log ‖z‖)) + regular ⊤ lp) with hT
  have hTm : Measurable T := by
    have h1 : Measurable fun G : Fld (⊤ : Window) =>
        (z, G + regular (⊤ : Window) (fun z => -γ * Real.log ‖z‖)) :=
      measurable_const.prodMk (IGBlueprint.Lib.N25_2.measurable_add_fld _)
    have h2 : Measurable fun G : Fld (⊤ : Window) =>
        chg γ ⊤ (fun w => w - z) (G + regular ⊤ (fun z => -γ * Real.log ‖z‖)) :=
      (meas_translate γ).comp h1
    exact measurable_nrm.comp ((IGBlueprint.Lib.N25_2.measurable_add_fld _).comp h2)
  have hTae : ∀ᵐ G ∂μ, T G ∉ M := by
    have hm1 : Measurable fun h : Fld (⊤ : Window) =>
        M.indicator (1 : Fld (⊤ : Window) → ℝ≥0∞) (nrm (chg γ ⊤ (fun w => w - z) h + regular ⊤ lp)) :=
      by
        have h5 : Measurable fun h : Fld (⊤ : Window) => (z, h) := measurable_prodMk_left
        exact Measurable.comp (g := fun p : ℂ × Fld (⊤ : Window) =>
          M.indicator (1 : Fld (⊤ : Window) → ℝ≥0∞) (nrm (chg γ ⊤ (fun w => w - p.1) p.2 + regular ⊤ lp)))
          hjoint h5
    have h1 : f z = ∫⁻ G, M.indicator 1 (T G) ∂μ := by
      simp only [f]
      rw [hmodel, lintegral_map hm1 (IGBlueprint.Lib.N25_2.measurable_add_fld _)]
    rw [h1] at hz
    have h6 : Measurable (M.indicator (1 : Fld (⊤ : Window) → ℝ≥0∞)) := measurable_one.indicator hMm
    have h2 := (lintegral_eq_zero_iff (h6.comp hTm)).1 hz
    filter_upwards [h2] with G hG2 hmem
    simp [indicator_of_mem hmem] at hG2
  refine ⟨T ⁻¹' Mᶜ, hTm hMm.compl, ?_, fun G hGS => ?_⟩
  · rw [preimage_compl, compl_compl]
    exact measure_eq_zero_iff_ae_notMem.2 hTae
  have h1 : P (nrm (chg γ ⊤ (fun w => w - z) (G + regular ⊤ (fun z => -γ * Real.log ‖z‖))
      + regular ⊤ lp)) := hMr _ hGS
  set k : Fld (⊤ : Window) := G + regular ⊤ (fun z => -γ * Real.log ‖z‖) with hk
  have h2 : P (chg γ ⊤ (fun w => w - z) k) := by
    set c : ℝ := -(chg γ ⊤ (fun w => w - z) k + regular ⊤ lp) (bumpT 0 0) with hc
    have h3 := hadd h1 (u := fun w => -c - lp w) (continuous_const.sub hlpc)
    have e : nrm (chg γ ⊤ (fun w => w - z) k + regular ⊤ lp) + regular ⊤ (fun w => -c - lp w) =
        chg γ ⊤ (fun w => w - z) k := by
      unfold nrm shift
      rw [← hc, add_assoc, add_assoc, ← regular_add (f := fun _ => c) (locInt_const c)
        (g := fun w => -c - lp w) (continuous_const.sub hlpc).locallyIntegrable,
        ← regular_add hlpc.locallyIntegrable
          (show LocallyIntegrable (fun w => c + (-c - lp w)) volume from
            (continuous_const.add (continuous_const.sub hlpc)).locallyIntegrable)]
      have : (fun w => lp w + (c + (-c - lp w))) = fun _ => (0 : ℝ) := by funext w; ring
      rw [this, reg_zero, add_zero]
    rwa [e] at h3
  have h4 := hchart h2 (conf_add z) (σ := fun w => w - z) (continuous_id.sub continuous_const)
    (fun w => add_sub_cancel_right w z) (fun w => sub_add_cancel w z)
  have e : chg γ ⊤ (fun w => w + z) (chg γ ⊤ (fun w => w - z) k) = k := by
    rw [chg_comp γ (conf_sub z) (conf_add z)]
    have : (fun w => w - z) ∘ (fun w => w + z) = id := by
      funext w; simp
    rw [this, chg_id]
  rwa [e] at h4

end CriticalFK.P11
