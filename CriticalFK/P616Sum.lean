import CriticalFK.P616Lat

/-! P616, the lateral field of the disk against the one of the sphere (3): the law. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Real
namespace CriticalFK.P616
open MoT MoT.S03F1 CriticalFK.S49

theorem harm_eval {a : Mode → ℝ} (h : Fine a) (φ : Test pWin) : regular pWin (harm a) φ = ∑' i, a i * coef φ i := by
  have hs : points pWin ⊆ Metric.ball 0 1 := fun u hu => mem_ball_zero_iff.2 (P603.mem_p.1 hu).2
  rw [Lib.N25_2.regular_apply ((h.cont.mono hs).locallyIntegrableOn pWin.isOpen.measurableSet) φ, (h.pairing φ).tsum_eq]

theorem harm_meas : AEMeasurable (fun a => regular pWin (harm a)) (iidGauss Mode) := by
  obtain ⟨T, hT, mT, h1⟩ : ∃ T, T ⊆ {a | Fine a} ∧ MeasurableSet T ∧ iidGauss Mode Tᶜ = 0 := by
    obtain ⟨N, hN, mN, h0⟩ := exists_measurable_superset_of_null (ae_iff.1 ae_fine)
    exact ⟨Nᶜ, fun a ha => by_contra fun h => ha (hN h), mN.compl, by rwa [compl_compl]⟩
  classical
  refine ⟨fun a => if a ∈ T then regular pWin (harm a) else 0, Lib.N2_3R.measurable_fld_iff.2 fun φ => ?_, ?_⟩
  · have hl : Tendsto (fun (s : Finset Mode) a => if a ∈ T then ∑ i ∈ s, a i * coef φ i else 0) atTop
        (𝓝 fun a => (if a ∈ T then regular pWin (harm a) else 0 : PField) φ) := by
      refine tendsto_pi_nhds.2 fun a => ?_
      by_cases ha : a ∈ T
      · simp only [ha, ite_true]
        rw [harm_eval (hT ha), ((hT ha).pairing φ).tsum_eq]
        exact (hT ha).pairing φ
      · simp only [ha, ite_false]
        exact tendsto_const_nhds
    refine measurable_of_tendsto_metrizable' atTop (fun s => ?_) hl
    exact Measurable.ite mT (Finset.measurable_sum _ fun i _ => (measurable_pi_apply i).mul_const _) measurable_const
  · have : ∀ᵐ a ∂iidGauss Mode, a ∈ T := h1
    filter_upwards [this] with a ha
    exact (ite_eq_left ha).symm

theorem harm_gauss : IsGauss pWin P603.mixK (iidGauss Mode) fun a => regular pWin (harm a) := by
  refine ⟨inferInstance, harm_meas, fun φ => ?_⟩
  rw [charGaussian_zero]
  refine char_series (coef_sq φ) ?_
  filter_upwards [ae_fine] with a ha
  rw [harm_eval ha, (ha.pairing φ).tsum_eq]
  exact ha.pairing φ

/-- The lateral field of the plane and the coefficients of the harmonic part. -/
abbrev LatSample := PlaneField × (Mode → ℝ)
def latLaw : Measure LatSample := (gaussField ⊤ latC).prod (iidGauss Mode)
instance : IsProbabilityMeasure latLaw := by unfold latLaw; infer_instance
def latSum (p : LatSample) : PField := restrictField pWin p.1 + regular pWin (harm p.2)

theorem latSum_meas : AEMeasurable latSum latLaw := by
  have h1 : AEMeasurable (fun p : LatSample => restrictField pWin p.1) latLaw :=
    ((Lib.N2_3R.measurable_restrictField (show pWin ≤ ⊤ from le_top)).comp measurable_fst).aemeasurable
  have h2 : AEMeasurable (fun p : LatSample => regular pWin (harm p.2)) latLaw :=
    harm_meas.comp_quasiMeasurePreserving (g := fun a => regular pWin (harm a)) Measure.quasiMeasurePreserving_snd
  have hm : Measurable fun p : PField × PField => p.1 + p.2 := Lib.N2_3R.measurable_fld_iff.2 fun φ =>
    ((measurable_eval φ).comp measurable_fst).add ((measurable_eval φ).comp measurable_snd)
  exact hm.comp_aemeasurable (h1.prodMk h2)

theorem latSum_gauss : IsGauss pWin latD latLaw latSum := by
  refine ⟨inferInstance, latSum_meas, fun φ => ?_⟩
  have hC : IsGaussField ⊤ latC (gaussField ⊤ latC) := by
    unfold gaussField; rw [dite_eq_left S03F3.exists_latC]; exact S03F3.exists_latC.choose_spec
  have e1 (p : LatSample) : cis (latSum p φ) = cis (p.1 (asTest ⊤ φ)) * cis (regular pWin (harm p.2) φ) := by
    show cis (restrictField pWin p.1 φ + regular pWin (harm p.2) φ) = _
    rw [Lib.N2_3R.restrictField_apply le_top, cis_eq, cis_eq, cis_eq, ← Complex.exp_add]
    congr 1; push_cast; ring
  have e2 : pair latC (asTest ⊤ φ) (asTest ⊤ φ) = pair latC φ φ := by
    unfold pair; simp only [asTest_apply le_top]
  have e3 : pair latD φ φ = pair latC φ φ + pair P603.mixK φ φ :=
    P603.pair_add_ker (P603.Ker.mono le_top (S03J1.ker_latC ⊤)) P603.ker_mix
      (Eventually.of_forall fun p _ _ => by unfold latD latC P603.mixK; ring) φ φ
  simp only [e1]
  rw [latLaw, integral_prod_mul (fun Y : PlaneField => cis (Y (asTest ⊤ φ))) fun a => cis (regular pWin (harm a) φ), harm_gauss.char φ,
    hC.2 (asTest ⊤ φ), charGaussian_zero, charGaussian_zero, charGaussian_zero, ← Complex.exp_add, e3, ← e2]
  congr 1; unfold pair; push_cast; ring

/-- **The lateral field of the disk is the one of the sphere plus an independent harmonic function.** -/
theorem halfLat_eq : latLaw.map latSum = halfLat := latSum_gauss.map_eq

end CriticalFK.P616
