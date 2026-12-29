import CriticalFK.P44CouplingFields

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P44
open S01

/-- The common product law is invariant under exchanging its two radial samples. -/
theorem swap_radials_preserving :
    MeasurePreserving (fun ω : ShapeSample => (ω.2.1, ω.1, ω.2.2)) shapeLaw shapeLaw := by
  have ha := measurePreserving_prodAssoc vectorWiener vectorWiener lateralLaw
  have hs := (Measure.measurePreserving_swap (μ := vectorWiener) (ν := vectorWiener)).prod
    (MeasurePreserving.id lateralLaw)
  exact ha.comp (hs.comp (MeasurePreserving.symm MeasurableEquiv.prodAssoc ha))

/-- Independence pulls back through a measure-preserving map. -/
theorem indep_pull {Ω Ω' A B : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
    [MeasurableSpace A] [MeasurableSpace B] {P : Measure Ω} {M : Measure Ω'}
    {T : Ω → Ω'} (hT : MeasurePreserving T P M) {f : Ω' → A} {g : Ω' → B}
    (hf : Measurable f) (hg : Measurable g) (h : IndepFun f g M) :
    IndepFun (fun ω => f (T ω)) (fun ω => g (T ω)) P := by
  rw [indepFun_iff_measure_inter_preimage_eq_mul] at h ⊢
  intro s t hs ht
  have h1 := h s t hs ht
  rw [← hT.map_eq, Measure.map_apply hT.measurable ((hf hs).inter (hg ht)),
    Measure.map_apply hT.measurable (hf hs), Measure.map_apply hT.measurable (hg ht)] at h1
  exact h1

/-- The Wiener product realizes the entire coupling without additional hypotheses. -/
theorem U2_2_Coupling_of : S01.U2_2_Coupling := by
  have hi : IndepFun (fun ω : ShapeSample => ω.1) (fun ω => (ω.2.1, ω.2.2)) shapeLaw :=
    indepFun_prod measurable_id measurable_id
  refine ⟨measurable_radialDeficit, measurable_cylinderShape,
    radial_starts_ae.mono (fun ω hω a => radial_continuous hω a),
    radial_drift_lipschitz, hi, ?_, ?_⟩
  · exact indep_pull swap_radials_preserving measurable_fst measurable_snd hi
  · intro γ hγ a _ha
    exact ⟨(measurable_shapeMeasure γ a).aemeasurable, shapeMeasure_weyl hγ a⟩

end CriticalFK.P44
