import CriticalFK.P476Split
import CriticalFK.S44Glue

/-! Product laws and transport of arbitrary almost-sure properties of the cut. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P476
open S05 S07

theorem mix_prod (ρ : Measure (ℝ × ℝ)) :
    (ρ.bind (J 2)).prod S44.critLaw = S44.cutMix ρ := by
  have := S44.critLaw_prob
  ext B hB
  change ((ρ.bind (J 2)).prod S44.critLaw) B = (ρ.bind S44.cutLaw) B
  rw [Measure.prod_apply hB, Measure.bind_apply hB S44.measurable_cutLaw.aemeasurable,
    Measure.lintegral_bind (P101.measurable_J (Or.inr rfl)).aemeasurable
      (measurable_measure_prodMk_left hB).aemeasurable]
  exact lintegral_congr fun z => (Measure.prod_apply hB).symm

theorem signed_meas (H : S44.Q13_transport) (c : ℝ) : Measurable (S44.signedSample c) := by
  have mG : Measurable fun r : SignedRecord => r.geometry := (comap_measurable _).fst
  exact measurable_fst.prodMk (mG.comp (H.1.comp
    (measurable_const.prodMk (measurable_fst.fst.snd.prodMk
      (measurable_fst.snd.prodMk measurable_snd)))))

theorem signed_law (H : S44.Q13_transport) (c : ℝ) (μ : Measure MarkedD) [SFinite μ]
    (hμ : ∀ᵐ d ∂μ, S44.GoodMarks d.1.2 d.2) :
    (μ.prod (S44.levelLaw c)).map (S44.signedSample c) = μ.prod S44.critLaw := by
  have := P166.gff_prob c
  have := S44.critLaw_prob
  ext B hB
  rw [Measure.map_apply (signed_meas H c) hB, Measure.prod_apply ((signed_meas H c) hB),
    Measure.prod_apply hB]
  apply lintegral_congr_ae
  filter_upwards [hμ] with d hd
  have hg : (S44.levelLaw c).map (fun J => (S44.signedExploration c d.1.2 d.2 J).geometry) = S44.critLaw := by
    have e : (fun J => (S44.signedExploration c d.1.2 d.2 J).geometry) =
        S44.crit ∘ S44.chordField c d.1.2 d.2 := funext fun J => S44.geometry_eq c _ _ J hd
    rw [e, ← Measure.map_map S44.measurable_crit (H.2.1 c _ _ hd).1, (H.2.1 c _ _ hd).2]
    rfl
  have hm : Measurable fun J => (S44.signedExploration c d.1.2 d.2 J).geometry :=
    ((signed_meas H c).comp (measurable_const.prodMk measurable_id)).snd
  rw [← hg, Measure.map_apply hm (measurable_prodMk_left hB)]
  rfl

theorem marked_good {P : Measure S10.MarkSample} (hP : S10.OrdinaryMarks P) (j : ℕ) :
    ∀ᵐ d ∂P.map (markedPair j), S44.GoodMarks d.1.2 d.2 := by
  have hC : MeasurableSet S04.boundaryCircle :=
    (isClosed_eq continuous_norm continuous_const).measurableSet
  refine (ae_map_iff (measurable_markedPair j).aemeasurable ?_).2
    (hP.2.mono fun m hm => P212.ordinary_marks hm j)
  exact (measurable_fst.snd hC).inter ((measurable_snd hC).inter
    (measurableSet_eq_fun measurable_fst.snd measurable_snd).compl)

theorem cut_transfer (H : S44.Q13_transport) {P : Measure S10.MarkSample}
    (hP : S10.OrdinaryMarks P) (hR : S10.ReadableMarks P) (c : ℝ) (j : ℕ)
    {R : CutSample → Prop} (h : ∀ ρ, S44.SplitLaw ρ → ∀ᵐ p ∂S44.cutMix ρ, R p) :
    ∀ᵐ w ∂P.prod (S44.levelLaw c), R (S44.signedSample c (markedPair j w.1, w.2)) := by
  have := hP.1
  have := P166.gff_prob c
  have := S44.critLaw_prob
  have hμ : IsProbabilityMeasure (P.map (markedPair j)) := P212.prob_map (measurable_markedPair j)
  obtain ⟨hρ, hdom⟩ := readable_mixture hP hR j
  have he := h _ hρ
  rw [← mix_prod] at he
  have he' := (hdom.prod (Measure.AbsolutelyContinuous.rfl (μ := S44.critLaw))).ae_le he
  rw [← signed_law H c _ (marked_good hP j)] at he'
  exact P212.ae_image (measurable_markedPair j)
    (ae_of_ae_map (signed_meas H c).aemeasurable he')

end CriticalFK.P476
