import CriticalFK.I01StatementsActual9

noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical

namespace CriticalFK.P569

/-- The measurable subset agrees with a completed-measurable event. -/
theorem core_ae {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {E : Set Ω}
    (h : NullMeasurableSet E μ) : I01.measurableCore μ E =ᵐ[μ] E := by
  simpa only [I01.measurableCore, compl_compl] using h.compl.toMeasurable_ae_eq.compl

/-- A positive event for a normalized restriction gives a positive event
for the original law, with the restriction retained as part of the event. -/
theorem normalized_event {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] {S E : Set Ω} (hS : MeasurableSet S)
    (hE : NullMeasurableSet E ((μ S)⁻¹ • μ.restrict S))
    (hpos : 0 < ((μ S)⁻¹ • μ.restrict S)
      (I01.measurableCore ((μ S)⁻¹ • μ.restrict S) E)) :
    NullMeasurableSet (E ∩ S) μ ∧ 0 < μ (E ∩ S) := by
  let ν := (μ S)⁻¹ • μ.restrict S
  have hc : (μ S)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr (measure_ne_top _ _)
  have heq : I01.measurableCore ν E =ᵐ[μ.restrict S] E := by
    exact (Measure.ae_ennreal_smul_measure_iff hc).mp (core_ae hE)
  have hei : I01.measurableCore ν E ∩ S =ᵐ[μ] E ∩ S := by
    have hh := (ae_restrict_iff' hS).mp heq
    filter_upwards [hh] with ω hω
    simp only [mem_inter_iff]
    exact propext (and_congr_left (fun hs => (hω hs).to_iff))
  refine ⟨((I01.measurableCore_measurable ν E).inter hS).nullMeasurableSet.congr hei, ?_⟩
  have hm : μ (I01.measurableCore ν E ∩ S) ≠ 0 := by
    intro hz
    have hz' : ν (I01.measurableCore ν E) = 0 := by
      change ((μ S)⁻¹ • μ.restrict S) _ = 0
      rw [Measure.smul_apply, Measure.restrict_apply (I01.measurableCore_measurable ν E), hz]
      simp
    exact (ne_of_gt hpos) hz'
  exact (measure_congr hei) ▸ (pos_iff_ne_zero.mpr hm)

/-- The two extension marginals give the original sample law. -/
theorem proposal_original_marginal (hf : I01.OrdinaryFieldExtension_repaired)
    (hp : I01.OrdinaryProposalRealization_repaired) {Ω : Type}
    [MeasurableSpace Ω] [StandardBorelSpace Ω] (x : I01.OrdinaryData Ω)
    (hx : I01.IsOrdinaryExtraction x) :
    (I01.ordinaryProposalLaw x).map (fun ω => ω.1.1) = x.law := by
  calc
    _ = ((I01.ordinaryProposalLaw x).map Prod.fst).map Prod.fst :=
      (Measure.map_map measurable_fst measurable_fst).symm
    _ = x.law := by rw [(hp Ω x hx).2.1, (hf Ω x hx).2.1]

/-- A slab is the normalized restriction of the original law. -/
theorem slab_eq {Ω : Type} [MeasurableSpace Ω] (x : I01.OrdinaryData Ω)
    (hh : Measurable x.height) (k : ℕ) :
    I01.ordinarySlabLaw x k = (x.law {ω | |x.height ω| ≤ (k : ℝ)})⁻¹ •
      x.law.restrict {ω | |x.height ω| ≤ (k : ℝ)} := by
  have hs : MeasurableSet {ω | |x.height ω| ≤ (k : ℝ)} := measurableSet_le hh.abs measurable_const
  have hi : (fun ω => if |x.height ω| ≤ (k : ℝ) then (1 : ℝ≥0∞) else 0) =
      ({ω | |x.height ω| ≤ (k : ℝ)} : Set Ω).indicator 1 := rfl
  rw [I01.ordinarySlabLaw, S15.weightedPrototype, hi,
    lintegral_indicator_one hs, withDensity_indicator_one hs]

/-- E9.9 supplies the safely bounded tolerance used by the visit record. -/
theorem visit_witness_of (h9 : I01.E9_9_actual) :
    I01.ForGapExtractions (fun _ _ _ x ξ D => ∀ η₀ : ℝ, 0 < η₀ →
      I01.OrdinaryWitnessSpec x ξ D (I01.upperReal x ξ D)
        (min η₀ (I01.upperReal x ξ D / 2)) (I01.visitChoice x ξ D η₀)) := by
  intro ξ D hD Ω _ _ x hu h0 h1 _ η₀ hη₀
  have hC : 0 < I01.upperReal x.val ξ D := ENNReal.toReal_pos h0.ne' h1.ne
  apply h9 ξ D hD Ω x hu h0 h1
  · exact lt_min hη₀ (half_pos hC)
  · exact lt_of_le_of_lt (min_le_right _ _) (half_lt_self hC)

/-- Positive mass is proved before any choice of mesh errors. -/
theorem visit_event_of (h9 : I01.E9_9_actual)
    (hf : I01.OrdinaryFieldExtension_repaired)
    (hp : I01.OrdinaryProposalRealization_repaired) :
    I01.ForGapExtractions (fun _ _ _ x ξ D => ∀ η₀ : ℝ, 0 < η₀ →
      IsProbabilityMeasure (I01.ordinaryProposalLaw x) ∧
      (I01.visitWitness x ξ D η₀).Safe ∧
      0 < (I01.visitChoice x ξ D η₀).1 ∧
      (I01.visitChoice x ξ D η₀).1 < min η₀ (I01.upperReal x ξ D / 2) ∧
      NullMeasurableSet (I01.visitEvent x ξ D η₀) (I01.ordinaryProposalLaw x) ∧
      0 < (I01.visitFamily x ξ D η₀).inputLaw (I01.visitFamily x ξ D η₀).event) := by
  intro ξ D hD Ω _ _ x hu h0 h1 hg η₀ hη₀
  have hw := visit_witness_of h9 ξ D hD Ω x hu h0 h1 hg η₀ hη₀
  have : IsProbabilityMeasure x.val.law := x.property.1.2.1
  let v := I01.visitWitness x.val ξ D η₀
  let E := v.event (x.val.passage ξ.val 0) (x.val.metric ξ D)
    (I01.upperReal x.val ξ D) (I01.visitChoice x.val ξ D η₀).1
  let S := {ω | |x.val.height ω| ≤ ((I01.visitChoice x.val ξ D η₀).2.2 : ℝ)}
  have hs : MeasurableSet S := measurableSet_le x.property.1.2.2.2.2.1.abs measurable_const
  have he : NullMeasurableSet (E ∩ S) x.val.law ∧ 0 < x.val.law (E ∩ S) := by
    apply normalized_event x.val.law hs
    · simpa only [slab_eq x.val x.property.1.2.2.2.2.1] using hw.2.2.2.2.1
    · simpa only [slab_eq x.val x.property.1.2.2.2.2.1] using hw.2.2.2.2.2.1
  have hmap := proposal_original_marginal hf hp x.val x.property.1
  have hm : MeasurePreserving (fun ω : I01.OrdinaryProposalSample Ω => ω.1.1)
      (I01.ordinaryProposalLaw x.val) x.val.law := ⟨measurable_fst.fst, hmap⟩
  have hev : I01.visitEvent x.val ξ D η₀ =
      (fun ω : I01.OrdinaryProposalSample Ω => ω.1.1) ⁻¹' (E ∩ S) := by
    rfl
  have hn : NullMeasurableSet (I01.visitEvent x.val ξ D η₀) (I01.ordinaryProposalLaw x.val) := by
    rw [hev]
    exact he.1.preimage hm.quasiMeasurePreserving
  refine ⟨(hp Ω x.val x.property.1).1, hw.2.2.2.1, hw.1, hw.2.1, hn, ?_⟩
  change 0 < I01.ordinaryProposalLaw x.val (I01.measurableCore _ (I01.visitEvent x.val ξ D η₀))
  rw [measure_congr (core_ae hn), hev, hm.measure_preimage he.1]
  exact he.2

/-- The fallback choices are measurable as well as the successful ones. -/
theorem recipe_measurable {Ω : Type} [MeasurableSpace Ω] (x : I01.OrdinaryData Ω)
    (ξ : Ioi (0 : ℝ)) (D : ST2.DGMetric) (η₀ : ℝ) (c : S15.GridCode) :
    Measurable (I01.visitRecipe x ξ D η₀ c) := by
  dsimp only [I01.visitRecipe]
  split
  · rename_i h
    exact h.choose_spec.1
  · exact measurable_const

theorem errors_measurable {Ω : Type} [MeasurableSpace Ω] (x : I01.OrdinaryData Ω)
    (ξ : Ioi (0 : ℝ)) (D : ST2.DGMetric) (η₀ : ℝ) (N : ℕ) :
    MeasurableSet ((I01.visitErrors x ξ D η₀).2 N) := by
  unfold I01.visitErrors
  split
  · rename_i h
    exact (h.choose_spec.1 N).2
  · exact MeasurableSet.empty

/-- All events and finite weights of the selected record are Borel. This
assertion concerns the measurable cores, not the raw eligible event. -/
theorem visit_record_of (hl : I01.L9_6_actual)
    (hp : I01.OrdinaryProposalRealization_repaired) :
    I01.ForGapExtractions (fun _ _ _ x ξ D => ∀ η₀ : ℝ,
      S18.Visits_measurable (I01.visitFamily x ξ D η₀)) := by
  intro ξ D hD Ω _ _ x hu h0 h1 hg η₀
  have hm := hl ξ D hD Ω x hu h0 h1 hg
  have hprob := (hp Ω x.val x.property.1).1
  let v := I01.visitFamily x.val ξ D η₀
  have hE : MeasurableSet v.event := I01.measurableCore_measurable _ _
  have hrel : ∀ N, MeasurableSet (v.relaxed N) := fun _ => I01.measurableCore_measurable _ _
  have hhit : ∀ N e, MeasurableSet (v.hit N e) := fun N _ =>
    (I01.measurableCore_measurable _ _).inter (errors_measurable x.val ξ D η₀ N)
  have hel : ∀ N e, MeasurableSet (v.eligible N e) := fun _ _ =>
    (I01.measurableCore_measurable _ _).inter (I01.measurableCore_measurable _ _)
  refine ⟨hprob, hprob, hE, hrel, fun N e => ⟨hhit N e, hel N e⟩, ?_, ?_⟩
  · intro N
    constructor
    · exact Finset.measurable_sum _ (fun e _ => measurable_const.indicator (hE.inter (hhit N e)))
    · exact Finset.measurable_sum _ (fun e _ => measurable_const.indicator (hel N e))
  · intro N e he
    change e ∈ Finset.image Encodable.encode _ at he
    obtain ⟨⟨c, a⟩, hca, rfl⟩ := Finset.mem_image.mp he
    have hc := (Finset.mem_product.mp hca).1
    have hb := hm.2.2.2.1 N c hc
    simpa only [v, I01.visitFamily, I01.visitsWith, I01.entryOf_encode] using ⟨hb.1, hb.2.1⟩

#print axioms visit_event_of
#print axioms visit_record_of
end CriticalFK.P569
