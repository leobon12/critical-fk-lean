import CriticalFK.P54OneSample
import CriticalFK.P54Support
import CriticalFK.P51Mixture

/-! Removing the independent translation after the sample chart is applied. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P54
open S01

def oneKernel {X E : Type} [MeasurableSpace X] [MeasurableSpace E]
    (M : X → Measure E) (x : X) : Measure (X × E) := (M x).map (Prod.mk x)

theorem measurable_oneKernel {X E : Type} [MeasurableSpace X] [MeasurableSpace E]
    {M : X → Measure E} (hM : Measurable M) (h1 : ∀ x, M x univ ≤ 1) :
    Measurable (oneKernel M) :=
  (P51.measurable_markedKernel hM h1).comp (measurable_id.prodMk measurable_id)

theorem map_bind_eq {X E F : Type} [MeasurableSpace X] [MeasurableSpace E]
    [MeasurableSpace F] (P : Measure X) {K : X → Measure E} {f : E → F}
    (hK : Measurable K) (hf : Measurable f) :
    (P.bind K).map f = P.bind (fun x => (K x).map f) := by
  rw [Measure.bind, ← Measure.join_map_map hf,
    Measure.map_map (Measure.measurable_map _ hf) hK]
  rfl

theorem oneKernel_eval {X E : Type} [MeasurableSpace X] [MeasurableSpace E]
    (M : X → Measure E) [∀ x, SigmaFinite (M x)] (x : X) :
    (sampleKernel 1 M x).map (fun p => (p.1, p.2 0)) = oneKernel M x := by
  have he : (iidSamples 1 (M x)).map (fun p => p 0) = M x := by
    simpa [iidSamples] using Measure.pi_map_eval (fun _ : Fin 1 => M x) (0 : Fin 1)
  have hm : Measurable (fun p : X × (Fin 1 → E) => (p.1, p.2 0)) :=
    measurable_fst.prodMk ((measurable_pi_apply 0).comp measurable_snd)
  rw [sampleKernel, Measure.map_map hm measurable_prodMk_left]
  change (iidSamples 1 (M x)).map (Prod.mk x ∘ (fun p => p 0)) = _
  calc
    _ = ((iidSamples 1 (M x)).map (fun p => p 0)).map (Prod.mk x) :=
      (Measure.map_map measurable_prodMk_left (measurable_pi_apply (0 : Fin 1))).symm
    _ = oneKernel M x := congrArg (Measure.map (Prod.mk x)) he

theorem one_sample_map {X E F : Type} [MeasurableSpace X] [MeasurableSpace E]
    [MeasurableSpace F] (P : Measure X) {M : X → Measure E}
    (hM : Measurable M) (h1 : ∀ x, M x univ ≤ 1)
    {f : X × E → F} (hf : Measurable f) :
    (P.bind (sampleKernel 1 M)).map (fun p => f (p.1, p.2 0)) =
      (P.bind (oneKernel M)).map f := by
  haveI (x : X) : IsFiniteMeasure (M x) := ⟨(h1 x).trans_lt ENNReal.one_lt_top⟩
  have he : Measurable (fun p : X × (Fin 1 → E) => (p.1, p.2 0)) :=
    measurable_fst.prodMk ((measurable_pi_apply 0).comp measurable_snd)
  have hfe : Measurable (fun p : X × (Fin 1 → E) => f (p.1, p.2 0)) := hf.comp he
  rw [map_bind_eq P (P51.measurable_sampleKernel hM h1 1) hfe,
    map_bind_eq P (measurable_oneKernel hM h1) hf]
  congr 1
  funext x
  rw [← oneKernel_eval M x, Measure.map_map hf he]
  rfl

theorem prod_bind_fst {X Y E : Type} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace E] (P : Measure X) (Q : Measure Y) [SFinite P]
    [IsProbabilityMeasure Q] {K : X → Measure E} (hK : Measurable K) :
    (P.prod Q).bind (fun p => K p.1) = P.bind K := by
  have hm : Measurable (fun p : X × Y => K p.1) := hK.comp measurable_fst
  ext A hA
  have hA' : Measurable (fun p : X × Y => K p.1 A) := (Measure.measurable_coe hA).comp hm
  rw [Measure.bind_apply hA hm.aemeasurable,
    Measure.bind_apply hA hK.aemeasurable,
    lintegral_prod _ hA'.aemeasurable]
  simp

def planeSampleLaw : Measure (ShapeSample × ℂ) :=
  shapeLaw.bind (oneKernel normalizedCylinderArea)

theorem measurable_planeSampleKernel : Measurable (oneKernel normalizedCylinderArea) :=
  measurable_oneKernel P51.measurable_normalizedCylinderArea P51.normalizedCylinderArea_le_one

theorem measurable_criticalField : Measurable criticalCylinderField :=
  P47.measurable_criticalCylinderField P51.measurable_lateralCritical

def normalizedSampleField (p : ShapeSample × ℂ) : CylinderField :=
  mulField (criticalCylinderField p.1, p.2)

theorem measurable_normalizedSampleField : Measurable normalizedSampleField :=
  measurable_mulField.comp ((measurable_criticalField.comp measurable_fst).prodMk measurable_snd)

theorem translated_normalized_law (h26 : S01.P2_6) (h22 : S01.L2_2)
    {q : ℝ → ℝ} (hq : SmoothTranslationDensity q) :
    (translatedOneSampleLaw q).map normalizedTranslatedField =
      planeSampleLaw.map normalizedSampleField := by
  let T : (ShapeSample × ℝ) × ℂ → CylinderField :=
    fun p => mulField (translatedCriticalField p.1, p.2)
  have hT : Measurable T := measurable_mulField.comp
    ((P51.measurable_translatedCriticalField.comp measurable_fst).prodMk measurable_snd)
  have hK := measurable_oneKernel P51.measurable_translatedCriticalArea P51.translatedCriticalArea_le_one
  let K : ShapeSample → Measure CylinderField :=
    fun ω => (oneKernel normalizedCylinderArea ω).map normalizedSampleField
  have hKm : Measurable K :=
    (Measure.measurable_map _ measurable_normalizedSampleField).comp measurable_planeSampleKernel
  have he : ∀ᵐ p ∂translatedLaw shapeLaw q,
      (oneKernel translatedCriticalArea p).map T = K p.1 := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (normalizedCylinderArea_good_of h26 h22)] with p hp
    have hscale : Measurable (fun z : ℂ => (Real.exp p.2 : ℂ) * z) :=
      measurable_const.mul measurable_id
    rw [oneKernel, Measure.map_map hT measurable_prodMk_left,
      translatedCriticalArea, translateArea,
      Measure.map_map (hT.comp measurable_prodMk_left) hscale]
    change (normalizedCylinderArea p.1).map _ =
      ((normalizedCylinderArea p.1).map (Prod.mk p.1)).map normalizedSampleField
    rw [Measure.map_map measurable_normalizedSampleField measurable_prodMk_left]
    apply Measure.map_congr
    have hz : ∀ᵐ z ∂normalizedCylinderArea p.1, z ≠ 0 :=
      measure_eq_zero_iff_ae_notMem.mp (hp.2.1 0)
    filter_upwards [hz] with z hz
    dsimp only [T, Function.comp_apply, normalizedSampleField, translatedCriticalField]
    rw [mulField_eq _ (mul_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _)) hz),
      mulField_eq _ hz, mul_translate_cancel hz]
  haveI := P51.smoothDensity_probability hq
  calc
    (translatedOneSampleLaw q).map normalizedTranslatedField =
        ((translatedLaw shapeLaw q).bind (oneKernel translatedCriticalArea)).map T :=
      one_sample_map _ P51.measurable_translatedCriticalArea P51.translatedCriticalArea_le_one hT
    _ = (translatedLaw shapeLaw q).bind (fun p => K p.1) := by
      rw [map_bind_eq _ hK hT]
      exact Measure.bind_congr_right he
    _ = shapeLaw.bind K := prod_bind_fst _ _ hKm
    _ = planeSampleLaw.map normalizedSampleField :=
      (map_bind_eq _ measurable_planeSampleKernel measurable_normalizedSampleField).symm

theorem planeSampleLaw_map_sphere :
    planeSampleLaw.map (fun p => (p.1, pt p.2)) = endSampleLaw := by
  have hm : Measurable (fun p : ShapeSample × ℂ => (p.1, pt p.2)) :=
    measurable_fst.prodMk (P49.measurable_pt.comp measurable_snd)
  rw [planeSampleLaw, map_bind_eq _ measurable_planeSampleKernel hm]
  congr 1
  funext ω
  rw [oneKernel, Measure.map_map hm measurable_prodMk_left,
    Measure.map_map measurable_prodMk_left P49.measurable_pt]
  rfl

theorem planeSampleLaw_fst (h26 : S01.P2_6) :
    planeSampleLaw.map Prod.fst = shapeLaw := by
  ext E hE
  rw [Measure.map_apply measurable_fst hE, planeSampleLaw,
    Measure.bind_apply (measurable_fst hE) measurable_planeSampleKernel.aemeasurable]
  calc
    _ = ∫⁻ ω, E.indicator (fun _ => (1 : ℝ≥0∞)) ω ∂shapeLaw := by
      apply lintegral_congr_ae
      filter_upwards [normalizedCylinderArea_probability_of h26] with ω hp
      haveI := hp
      rw [oneKernel, Measure.map_apply measurable_prodMk_left (measurable_fst hE)]
      by_cases hω : ω ∈ E <;> simp [hω, Set.preimage, Set.indicator]
    _ = _ := by simp only [lintegral_indicator hE, lintegral_one, Measure.restrict_apply_univ]

theorem planeSampleLaw_ae_shape (h26 : S01.P2_6) {R : ShapeSample → Prop}
    (hr : ∀ᵐ ω ∂shapeLaw, R ω) : ∀ᵐ p ∂planeSampleLaw, R p.1 := by
  rw [← planeSampleLaw_fst h26] at hr
  exact ae_of_ae_map measurable_fst.aemeasurable hr

theorem planeSampleLaw_nonzero (h26 : S01.P2_6) (h22 : S01.L2_2) :
    ∀ᵐ p ∂planeSampleLaw, p.2 ≠ 0 := by
  apply P11.ae_bind_of_measurable measurable_planeSampleKernel.aemeasurable
    ((measurable_snd (measurableSet_singleton 0)).compl)
  filter_upwards [normalizedCylinderArea_good_of h26 h22] with ω hω
  apply (ae_map_iff measurable_prodMk_left.aemeasurable
    ((measurable_snd (measurableSet_singleton 0)).compl)).mpr
  exact measure_eq_zero_iff_ae_notMem.mp (hω.2.1 0)

theorem translatedOneSampleLaw_nonzero (h26 : S01.P2_6) (h22 : S01.L2_2)
    (q : ℝ → ℝ) : ∀ᵐ p ∂translatedOneSampleLaw q, p.2 0 ≠ 0 := by
  have hE : MeasurableSet {p : (ShapeSample × ℝ) × (Fin 1 → ℂ) | p.2 0 ≠ 0} :=
    (((measurable_pi_apply 0).comp measurable_snd) (measurableSet_singleton 0)).compl
  apply P11.ae_bind_of_measurable (P51.sampleKernel_measurable 1).aemeasurable hE
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (normalizedCylinderArea_good_of h26 h22)] with p hp
  apply (ae_map_iff measurable_prodMk_left.aemeasurable hE).mpr
  haveI : IsFiniteMeasure (translatedCriticalArea p) :=
    ⟨(P51.translatedCriticalArea_le_one p).trans_lt ENNReal.one_lt_top⟩
  have hs : Measurable (fun z : ℂ => (Real.exp p.2 : ℂ) * z) :=
    measurable_const.mul measurable_id
  have hn : ∀ᵐ z ∂translatedCriticalArea p, z ≠ 0 := by
    apply (ae_map_iff hs.aemeasurable (measurableSet_singleton 0).compl).mpr
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp (hp.2.1 0)] with z hz
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _)) hz
  exact (Measure.quasiMeasurePreserving_eval (fun _ : Fin 1 => translatedCriticalArea p) 0).ae hn

end CriticalFK.P54
