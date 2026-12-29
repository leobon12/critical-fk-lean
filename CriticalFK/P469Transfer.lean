import CriticalFK.P469Gauge
import CriticalFK.P469Input

/-! Null events transferred by the dilation-invariant identity `Q14_link`. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical

namespace CriticalFK.P469
open S44

theorem link_ae_zero (hL : Q14_link) (c : ℝ) {F : Duo → ℝ≥0∞}
    (hm : Measurable F) (hi : DuoInvariant F) (h0 : ∫⁻ x, F x ∂duoLaw = 0) :
    ∀ᵐ z ∂volume.restrict F04.positiveQuadrant,
      ∀ᵐ w ∂S07.signedInputLaw z c, F (duoOf c w) = 0 := by
  have hQ : MeasurableSet F04.positiveQuadrant :=
    (measurableSet_lt measurable_const measurable_fst).inter
      (measurableSet_lt measurable_const measurable_snd)
  let f : ℝ × ℝ → ℝ≥0∞ := fun z => ∫⁻ w, F (borelDuo c w) ∂S07.signedInputLaw z c
  have hf : Measurable f :=
    (Measure.measurable_lintegral (hm.comp (measurable_borelDuo c))).comp (measurable_input_law c)
  have he : ∀ z ∈ F04.positiveQuadrant,
      f z = ∫⁻ w, F (duoOf c w) ∂S07.signedInputLaw z c := fun z hz =>
    lintegral_congr_ae ((borelDuo_ae_eq hz c).mono fun w hw => congrArg F hw)
  have hw : Measurable fun z : ℝ × ℝ => ENNReal.ofReal ((z.1 + z.2) ^ (-2 : ℝ)) :=
    (measurable_fst.add measurable_snd).pow_const _ |>.ennreal_ofReal
  have hz0 : ∫⁻ z in F04.positiveQuadrant,
      ENNReal.ofReal ((z.1 + z.2) ^ (-2 : ℝ)) * f z = 0 := by
    rw [setLIntegral_congr_fun hQ
      (fun z hz => congrArg (fun a => ENNReal.ofReal ((z.1 + z.2) ^ (-2 : ℝ)) * a) (he z hz)),
      ← (hL c).2 F hm hi, h0]
  have ha := (lintegral_eq_zero_iff (hw.mul hf)).1 hz0
  filter_upwards [ha, ae_restrict_mem hQ] with z hz hq
  have hp : ENNReal.ofReal ((z.1 + z.2) ^ (-2 : ℝ)) ≠ 0 :=
    (ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos (add_pos hq.1 hq.2) _)).ne'
  have hf0 : f z = 0 := (mul_eq_zero.1 hz).resolve_left hp
  rw [he z hq] at hf0
  exact (lintegral_eq_zero_iff' (hm.comp_aemeasurable ((hL c).1 z hq).1)).1 hf0

theorem link_ae_gauge (hL : Q14_link) (c : ℝ) {G : Set HField}
    (hG : MeasurableSet G)
    (hg : ∀ h ∈ G, P282.Dil 2 h ∧ P282.Mass 2 h)
    (hi : ∀ a : ℝ, 0 < a → ∀ h, chg 2 hWin (mulChart a) h ∈ G ↔ h ∈ G)
    {P : Duo → Prop} (hP : ∀ᵐ x ∂duoLaw, P (gaugeDuo G x)) :
    ∀ᵐ z ∂volume.restrict F04.positiveQuadrant,
      ∀ᵐ w ∂S07.signedInputLaw z c, P (gaugeDuo G (duoOf c w)) := by
  let : SFinite duoLaw := by unfold duoLaw S41.D2; infer_instance
  have hm := measurable_gaugeDuo hG
  have hmap := ThickPoints.Ha.ae_map_of_ae hm hP
  obtain ⟨N, hN, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 hmap)
  let F : Duo → ℝ≥0∞ := N.indicator 1
  have hFm : Measurable F := measurable_one.indicator hNm
  have h0 : ∫⁻ x, F (gaugeDuo G x) ∂duoLaw = 0 := by
    rw [← lintegral_map hFm hm, lintegral_indicator_one hNm, hN0]
  have H := link_ae_zero hL c (hFm.comp hm) (invariant_gauge_test hg hi F) h0
  refine H.mono fun z hz => hz.mono fun w hw => ?_
  by_contra hn
  have hn' := hN hn
  change N.indicator (1 : Duo → ℝ≥0∞) (gaugeDuo G (duoOf c w)) = 0 at hw
  rw [indicator_of_mem hn'] at hw
  exact one_ne_zero hw

end CriticalFK.P469

#print axioms CriticalFK.P469.link_ae_zero
#print axioms CriticalFK.P469.link_ae_gauge
