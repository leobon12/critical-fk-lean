import CriticalFK.P469DecodedLaw
import CriticalFK.P469GaugeTransfer
import CriticalFK.P469CornerMixture

/-! Transfer of the joint starting-split and decoded-path law through Q14. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical

namespace CriticalFK.P469
open S41 S44

theorem measurable_rootLengths : Measurable rootLengths :=
  Measurable.of_eval fun s => ((P291.measurable_len (ofSide7 s)).comp measurable_fst).ennreal_toReal

theorem rootLengths_gauge {G : Set HField}
    (hg : ∀ h ∈ G, P282.Dil 2 h ∧ P282.Mass 2 h) {x : Duo} (hx : x.1 ∈ G) :
    rootLengths (gaugeDuo G x) = rootLengths x := by
  funext s
  unfold gaugeDuo
  rw [ite_eq_left hx]
  change (len 2 (ofSide7 s) (chg 2 hWin (mulChart (gaugeRadius x.1)) x.1)).toReal = _
  rw [len_dil_of_cov (hg x.1 hx).1 (gaugeRadius_pos x.1)]
  rfl

theorem ae_gauge_roots {G : Set HField}
    (hg : ∀ h ∈ G, P282.Dil 2 h ∧ P282.Mass 2 h)
    (hGa : ∀ᵐ h ∂D2, h ∈ G) :
    ∀ᵐ x ∂duoLaw, rootLengths (gaugeDuo G x) = rootLengths x := by
  let : SFinite D2 := by unfold D2; infer_instance
  let : IsProbabilityMeasure zeroLaw := zeroLaw_probability
  exact (Measure.quasiMeasurePreserving_fst.ae hGa).mono fun _ hx => rootLengths_gauge hg hx

theorem ae_input_gauge_roots (hL : Q14_link) (c : ℝ) {G : Set HField}
    (hG : MeasurableSet G) (hg : ∀ h ∈ G, P282.Dil 2 h ∧ P282.Mass 2 h)
    (hGa : ∀ᵐ h ∂D2, h ∈ G)
    (hi : ∀ a : ℝ, 0 < a → ∀ h, chg 2 hWin (mulChart a) h ∈ G ↔ h ∈ G) :
    ∀ᵐ z ∂splitBase, ∀ᵐ w ∂S07.signedInputLaw z c,
      sidePair (rootLengths (gaugeDuo G (borelDuo c w))) = z := by
  filter_upwards [link_ae_first_mem hL c hG hGa hi,
    ae_restrict_mem measurableSet_quadrant] with z hmem hz
  filter_upwards [hmem, ((hL c).1 z hz).2, borelDuo_ae_eq hz c] with w hw hlen he
  rw [he, rootLengths_gauge hg hw]
  change ((len 2 .right (duoOf c w).1).toReal, (len 2 .left (duoOf c w).1).toReal) = z
  rw [hlen.1, hlen.2, ENNReal.toReal_ofReal hz.1.le, ENNReal.toReal_ofReal hz.2.le]

/-- Q12 and the invariant Q14 identity give all joint tests of the disk
decoder and its starting split. -/
theorem linked_path_tests (hL : Q14_link) (c : ℝ) {G : Set HField}
    (hG : MeasurableSet G) (hg : ∀ h ∈ G, P282.Dil 2 h ∧ P282.Mass 2 h)
    (hGa : ∀ᵐ h ∂D2, h ∈ G)
    (hi : ∀ a : ℝ, 0 < a → ∀ h, chg 2 hWin (mulChart a) h ∈ G ↔ h ∈ G)
    {g : Duo → S07.CornerPath} (hgm : Measurable g) {k : ℝ≥0∞}
    (hlaw : duoLaw.map (fun x => (rootLengths x, g (gaugeDuo G x))) = k • S42.cornerMix)
    {F : (ℝ × ℝ) × S07.CornerPath → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ z, ∫⁻ w, F (z, g (gaugeDuo G (borelDuo c w))) ∂S07.signedInputLaw z c ∂splitMix =
      k * ∫⁻ z, ∫⁻ v, F (z, v) ∂S07.cornerLaw z ∂splitMix := by
  let B : Duo → ℝ≥0∞ := fun x => F (sidePair (rootLengths x), g x)
  have hB : Measurable B :=
    hF.comp ((measurable_sidePair.comp measurable_rootLengths).prodMk hgm)
  have hD : Measurable fun x : Duo => (rootLengths x, g (gaugeDuo G x)) :=
    measurable_rootLengths.prodMk (hgm.comp (measurable_gaugeDuo hG))
  have hF' : Measurable fun q : (S07.Side → ℝ) × S07.CornerPath => F (sidePair q.1, q.2) :=
    hF.comp ((measurable_sidePair.comp measurable_fst).prodMk measurable_snd)
  have hleft : ∫⁻ x, B (gaugeDuo G x) ∂duoLaw =
      k * ∫⁻ z, ∫⁻ v, F (z, v) ∂S07.cornerLaw z ∂splitMix := by
    calc ∫⁻ x, B (gaugeDuo G x) ∂duoLaw =
        ∫⁻ x, F (sidePair (rootLengths x), g (gaugeDuo G x)) ∂duoLaw :=
      lintegral_congr_ae ((ae_gauge_roots hg hGa).mono fun x hx => by dsimp only [B]; rw [hx])
    _ = ∫⁻ q, F (sidePair q.1, q.2) ∂duoLaw.map
        (fun x => (rootLengths x, g (gaugeDuo G x))) := (lintegral_map hF' hD).symm
    _ = _ := by rw [hlaw, lintegral_smul_measure, smul_eq_mul, cornerMix_lintegral hF]
  have hlink := (hL c).2 (B ∘ gaugeDuo G) (hB.comp (measurable_gaugeDuo hG))
    (invariant_gauge_test hg hi B)
  rw [splitMix, lintegral_withDensity_eq_lintegral_mul_non_measurable _
    measurable_splitWeight (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine (Eq.trans ?_ hlink.symm).trans hleft
  apply lintegral_congr_ae
  filter_upwards [ae_input_gauge_roots hL c hG hg hGa hi,
    ae_restrict_mem measurableSet_quadrant] with z hr hz
  dsimp only [Pi.mul_apply, splitWeight]
  congr 1
  apply lintegral_congr_ae
  filter_upwards [hr, borelDuo_ae_eq hz c] with w hw he
  change F (z, g (gaugeDuo G (borelDuo c w))) =
    F (sidePair (rootLengths (gaugeDuo G (duoOf c w))), g (gaugeDuo G (duoOf c w)))
  rw [← he, hw]

end CriticalFK.P469

#print axioms CriticalFK.P469.linked_path_tests
