import CriticalFK.P1183Mean

/-! P1183, 5: the extended mean on a success event. The probability is
conditioned on the event and the record is read on a copy of the sample space. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory Metric IGBlueprint
open scoped ENNReal
namespace CriticalFK.P1183
open S10 P801 IGBlueprint.Lib LQGMetric

/-- The sample space with the sigma-algebra of the record. -/
def Copy (Ω : Type) (_𝒢 : MeasurableSpace Ω) : Type := Ω

instance (Ω : Type) (𝒢 : MeasurableSpace Ω) : MeasurableSpace (Copy Ω 𝒢) := 𝒢

/-- Reading a sample in the copy. -/
def rd {Ω : Type} (𝒢 : MeasurableSpace Ω) : Ω → Copy Ω 𝒢 := fun ω => ω

section Record
variable {Ω : Type} {𝒢 : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {U : Window} {G : Set Ω}

omit [IsProbabilityMeasure P] in
theorem restrict_cond {E : Set Ω} (hE : MeasurableSet E) (hEG : E ⊆ G) :
    (P[|G]).restrict E = (P G)⁻¹ • P.restrict E := by
  rw [ProbabilityTheory.cond, Measure.restrict_smul, Measure.restrict_restrict hE,
    inter_eq_self_of_subset_left hEG]

theorem ae_cond (hG : MeasurableSet G) {p : Ω → Prop} (h : ∀ᵐ ω ∂P[|G], p ω) :
    ∀ᵐ ω ∂P, ω ∈ G → p ω := by
  rw [← ae_restrict_iff' hG]
  rw [ProbabilityTheory.cond] at h
  exact (Measure.ae_ennreal_smul_measure_iff (ENNReal.inv_ne_zero.2 (measure_ne_top P G))).1 h

/-- **The conditional mean extends over the origin on the success event.** -/
theorem exists_record (hle : 𝒢 ≤ mΩ) (hb : Bornology.IsBounded (points U))
    (hG : MeasurableSet[𝒢] G) (h0 : P G ≠ 0) {h : Ω → Fld U} (hm : Measurable h)
    {g : Ω → Fld (punct U)} (gm : Measurable[𝒢] g) {O : Ω → Window} (om : Measurable[𝒢] O)
    (hO : ∀ ω, O ω ≤ U) {ns : Test U → ℕ → ℕ} (mono : ∀ φ, StrictMono (ns φ))
    (lim : ∀ φ, ∀ᵐ ω ∂P, Tendsto (fun n => h ω (up (cut (ns φ n) φ))) atTop (𝓝 (h ω φ)))
    (cond : ∀ E, MeasurableSet[𝒢] E → E ⊆ G → ∀ χ : Test (punct U),
      ∫ ω in E, cis (h ω (up χ)) ∂P =
        ∫ ω in E, charGaussian (g ω χ) (greenCov (points (O ω)) χ χ) ∂P) :
    ∃ g' : Ω → Fld U, FullRecordOn 𝒢 P U G h g' O ∧
      (∀ φ, ∀ᵐ ω ∂P, ω ∈ G → Tendsto (fun n => g ω (cut (ns φ n) φ)) atTop (𝓝 (g' ω φ))) ∧
      ∀ᵐ ω ∂P, ω ∈ G → ∀ χ, g' ω (up χ) = g ω χ := by
  have hG' : MeasurableSet G := hle _ hG
  have hQ : IsProbabilityMeasure (P[|G]) := cond_isProbabilityMeasure h0
  have hF : Measurable (rd 𝒢) := fun s hs => hle _ hs
  have hac : P[|G] ≪ P := ProbabilityTheory.cond_absolutelyContinuous
  let gX : Copy Ω 𝒢 → Fld (punct U) := g
  let OX : Copy Ω 𝒢 → Window := O
  have gmX : Measurable gX := gm
  have omX : Measurable OX := om
  have hGX : @MeasurableSet (Copy Ω 𝒢) _ G := hG
  -- integrals over a recorded event only see the success event
  have hGc : ∀ᵐ ω ∂P[|G], ω ∈ G := ProbabilityTheory.ae_cond_mem hG'
  have cut_int : ∀ (B : Set Ω) (f : Ω → ℂ), MeasurableSet B →
      ∫ ω in B, f ω ∂P[|G] = (P G)⁻¹.toReal • ∫ ω in B ∩ G, f ω ∂P := fun B f hB => by
    have h1 : ∫ ω in B, f ω ∂P[|G] = ∫ ω in B ∩ G, f ω ∂P[|G] :=
      setIntegral_congr_set (by
        filter_upwards [hGc] with ω hω
        exact propext ⟨fun h => ⟨h, hω⟩, fun h => h.1⟩)
    rw [h1, restrict_cond (hB.inter hG') inter_subset_right, integral_smul_measure]
  have green : ∀ φ : Test U, AEMeasurable (fun x => greenCov (points (OX x)) φ φ)
      ((P[|G]).map (rd 𝒢)) := fun φ =>
    (N25_1.aemeasurable_greenCov_window ((ae_map_iff omX.aemeasurable
      (N25_1.measurableSet_le_window U)).2 (ae_of_all _ hO)) φ).comp_measurable omX
  have R : Rec (P[|G]) (rd 𝒢) h gX OX ns := {
    bdd := hb
    hF := hF
    hm := hm
    gm := gmX
    om := omX
    sub := ae_of_all _ hO
    mono := mono
    lim := fun φ => hac.ae_le (lim φ)
    cond := fun B hB χ => by
      have h1 : AEStronglyMeasurable
          (fun x => charGaussian (gX x χ) (greenCov (points (OX x)) χ χ))
          ((P[|G]).map (rd 𝒢)) := by
        have h2 := green (up χ)
        simp only [coe_up] at h2
        exact (P1152.continuous_charGaussian.measurable.comp_aemeasurable
          (((measurable_distOn_apply χ).comp gmX).aemeasurable.prodMk h2)).aestronglyMeasurable
      rw [setIntegral_map hB h1 hF.aemeasurable, cut_int _ _ (hF hB), cut_int _ _ (hF hB)]
      congr 1
      exact cond _ (hB.inter hGX) inter_subset_right χ }
  obtain ⟨g', g'm, hg'⟩ := R.exists_mean
  refine ⟨g', ?_, fun φ => ae_cond hG' (ae_of_ae_map hF.aemeasurable (hg' φ)),
    ae_cond hG' (ae_of_ae_map hF.aemeasurable (R.mean_restrict hg'))⟩
  refine ⟨hle, hm, g'm, om, hG, ae_of_all _ fun ω _ => hO ω, fun E hE hEG φ => ?_⟩
  have hEX : @MeasurableSet (Copy Ω 𝒢) _ E := hE
  have h1 := R.cond_mean hg' hEX φ
  have h5 : AEStronglyMeasurable
      (fun x => charGaussian (g' x φ) (greenCov (points (OX x)) φ φ)) ((P[|G]).map (rd 𝒢)) :=
    R.aesm ((measurable_distOn_apply φ).comp g'm) φ
  rw [setIntegral_map hEX h5 hF.aemeasurable,
    cut_int _ _ (hF hEX), cut_int _ _ (hF hEX)] at h1
  have h2 : (P G)⁻¹.toReal ≠ 0 :=
    (ENNReal.toReal_pos (ENNReal.inv_ne_zero.2 (measure_ne_top P G)) (ENNReal.inv_ne_top.2 h0)).ne'
  have h3 := smul_right_injective ℂ h2 h1
  have h4 : rd 𝒢 ⁻¹' E ∩ G = E := inter_eq_self_of_subset_left hEG
  rw [h4] at h3
  exact h3

end Record
end CriticalFK.P1183
