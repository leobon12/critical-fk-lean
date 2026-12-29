import CriticalFK.P569Measurable
import CriticalFK.P569Visits
import CriticalFK.I01StatementsOrdinaryFields

noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical

namespace CriticalFK.P569

/-- A path meets an open set during a random closed time interval. The
interval endpoints may initially be only completed-measurable. -/
theorem interval_visit_null {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] {O : Window} {γ : Ω → C(ℝ, O)}
    (hγ : Measurable γ) {L : Ω → ℝ} (hL : AEMeasurable L μ)
    {V : Set O} (hV : IsOpen V) :
    NullMeasurableSet {ω | ∃ t ∈ Icc (L ω / 4) (3 * L ω / 4), γ ω t ∈ V} μ := by
  let l := hL.mk L
  let B : Set (Ω × ℝ) := {z | z.2 ∈ Icc (l z.1 / 4) (3 * l z.1 / 4) ∧ γ z.1 z.2 ∈ V}
  have hB : MeasurableSet B := by
    refine ((measurableSet_le ?_ measurable_snd).inter
      (measurableSet_le measurable_snd ?_)).inter ?_
    · exact ((hL.measurable_mk.comp measurable_fst).div_const 4)
    · exact (measurable_const.mul (hL.measurable_mk.comp measurable_fst)).div_const 4
    · have he : Measurable (fun p : C(ℝ, O) × ℝ => p.1 p.2) :=
        (ContinuousEval.continuous_eval).measurable
      exact (he.comp ((hγ.comp measurable_fst).prodMk measurable_snd)) hV.measurableSet
  have he : {ω | ∃ t ∈ Icc (l ω / 4) (3 * l ω / 4), γ ω t ∈ V} = Prod.fst '' B := by
    ext ω
    simp [B]
  have hnull := he ▸ P368.null_projection μ hB
  apply hnull.congr
  filter_upwards [hL.ae_eq_mk] with ω hω
  simp only [l, hω]

/-- The geodesic selector is Borel even in its constant fallback branch. -/
theorem geodesic_measurable {Ω : Type} [MeasurableSpace Ω]
    (x : I01.OrdinaryData Ω) (ξ : Ioi (0 : ℝ)) (D : ST2.DGMetric)
    (v : S18.Witness I01.prototypeChart.1) (C η : ℝ) :
    Measurable (I01.ordinaryGeodesic x ξ D v C η) := by
  unfold I01.ordinaryGeodesic
  split
  · rename_i h
    exact h.choose_spec.1
  · exact measurable_const

/-- All relaxed events have completed-measurable versions, also for negative
error parameters; this is independent of choosing any error sequence. -/
theorem relaxed_event_of (h9 : I01.E9_9_actual) (hv : I01.Comparison_versions)
    (hf : I01.OrdinaryFieldExtension_repaired)
    (hp : I01.OrdinaryProposalRealization_repaired) :
    I01.ForGapExtractions (fun _ _ _ x ξ D => ∀ η₀ : ℝ, 0 < η₀ →
      ∀ e, NullMeasurableSet (I01.relaxedEvent x ξ D η₀ e) (I01.ordinaryProposalLaw x)) := by
  intro ξ D hD Ω _ _ x hu h0 h1 hg η₀ hη₀ e
  have hw := visit_witness_of h9 ξ D hD Ω x hu h0 h1 hg η₀ hη₀
  have : IsProbabilityMeasure x.val.law := x.property.1.2.1
  let v := I01.visitWitness x.val ξ D η₀
  have hs : v.Safe := hw.2.2.2.1
  have hd : Measurable (x.val.metric ξ D) :=
    (hv ξ D hD Ω x.val x.property.1 x.property.2).1 0
  have hL : AEMeasurable (fun ω => v.length (x.val.metric ξ D ω)) x.val.law :=
    internal_aemeasurable x.val.law hd hs.2.1 measurable_const measurable_const
  have hx : ∀ p, AEMeasurable (fun ω => v.exit (x.val.metric ξ D ω) p) x.val.law := fun _ =>
    exit_aemeasurable x.val.law hd hs.2.1 (hs.2.1.measurableSet.diff hs.2.2.2.2.1.measurableSet)
      measurable_const
  have hF := certificate_measurable (ordinary_reader_of hv ξ D hD x 0) hs.1 v.p₀ v.p₁
  let R : Set Ω := {ω |
    ENNReal.ofReal v.A ≤ v.length (x.val.metric ξ D ω) + ENNReal.ofReal e ∧
    v.length (x.val.metric ξ D ω) ≤ ENNReal.ofReal (v.A₁ + e) ∧
    (∀ p ∈ ({v.p₀, v.p₁} : Set I01.prototypeChart.1),
      ENNReal.ofReal v.s₀ * v.length (x.val.metric ξ D ω) ≤
        v.exit (x.val.metric ξ D ω) p + ENNReal.ofReal ((1 + v.s₀) * e)) ∧
    ENNReal.ofReal (I01.upperReal x.val ξ D - (I01.visitChoice x.val ξ D η₀).1) *
        v.length (x.val.metric ξ D ω) ≤ S17.F_U (x.val.passage ξ.val 0) ω v.U v.p₀ v.p₁ +
          ENNReal.ofReal ((1 + I01.upperReal x.val ξ D) * e) ∧
    |x.val.height ω| ≤ ((I01.visitChoice x.val ξ D η₀).2.2 : ℝ) + e}
  have hR : NullMeasurableSet R x.val.law := by
    have hex : ∀ p, NullMeasurableSet {ω | ENNReal.ofReal v.s₀ * v.length (x.val.metric ξ D ω) ≤
        v.exit (x.val.metric ξ D ω) p + ENNReal.ofReal ((1 + v.s₀) * e)} x.val.law := fun p =>
      nullMeasurableSet_le (aemeasurable_const.mul hL) ((hx p).add aemeasurable_const)
    simp only [R, forall_mem_insert, forall_mem_singleton]
    exact (nullMeasurableSet_le aemeasurable_const (hL.add aemeasurable_const)).inter
        ((nullMeasurableSet_le hL aemeasurable_const).inter
        (((hex v.p₀).inter (hex v.p₁)).inter
        ((nullMeasurableSet_le (aemeasurable_const.mul hL) (hF.aemeasurable.add aemeasurable_const)).inter
        (measurableSet_le x.property.1.2.2.2.2.1.abs measurable_const).nullMeasurableSet)))
  have hm : MeasurePreserving (fun ω : I01.OrdinaryProposalSample Ω => ω.1.1)
      (I01.ordinaryProposalLaw x.val) x.val.law :=
    ⟨measurable_fst.fst, proposal_original_marginal hf hp x.val x.property.1⟩
  exact hR.preimage hm.quasiMeasurePreserving

/-- Raw hits are completed-measurable; no uniqueness or geometric property
of the selected curve is needed for this measurability assertion. -/
theorem hit_event_of (h9 : I01.E9_9_actual) (hv : I01.Comparison_versions)
    (hr : I01.OrdinaryRetainedMeasurable) (hf : I01.OrdinaryFieldExtension_repaired)
    (hp : I01.OrdinaryProposalRealization_repaired) (hl : I01.L9_6_actual) :
    I01.ForGapExtractions (fun _ _ _ x ξ D => ∀ η₀ : ℝ, 0 < η₀ →
      ∀ c a, NullMeasurableSet (I01.visitHit x ξ D η₀ c a) (I01.ordinaryProposalLaw x)) := by
  intro ξ D hD Ω _ _ x hu h0 h1 hg η₀ hη₀ c a
  have hw := visit_witness_of h9 ξ D hD Ω x hu h0 h1 hg η₀ hη₀
  have hmod := hl ξ D hD Ω x hu h0 h1 hg
  have : IsProbabilityMeasure x.val.law := x.property.1.2.1
  let v := I01.visitWitness x.val ξ D η₀
  have hs : v.Safe := hw.2.2.2.1
  have hd : Measurable (x.val.metric ξ D) :=
    (hv ξ D hD Ω x.val x.property.1 x.property.2).1 0
  have hL : AEMeasurable (fun ω => (v.length (x.val.metric ξ D ω)).toReal) x.val.law :=
    (internal_aemeasurable x.val.law hd hs.2.1 measurable_const measurable_const).ennreal_toReal
  have hγ := geodesic_measurable x.val ξ D v (I01.upperReal x.val ξ D)
    (I01.visitChoice x.val ξ D η₀).1
  have hh := interval_visit_null x.val.law hγ hL
    (Metric.isOpen_ball.preimage continuous_subtype_val :
      IsOpen {z : I01.prototypeChart.1 | z.1 ∈ S15.shellHole I01.shellGeometry (I01.actualShell c)})
  have hm : MeasurePreserving (fun ω : I01.OrdinaryProposalSample Ω => ω.1.1)
      (I01.ordinaryProposalLaw x.val) x.val.law :=
    ⟨measurable_fst.fst, proposal_original_marginal hf hp x.val x.property.1⟩
  have hhole : NullMeasurableSet (I01.visitedHole x.val ξ D η₀ c) (I01.ordinaryProposalLaw x.val) :=
    hh.preimage hm.quasiMeasurePreserving
  have hgood : MeasurableSet (I01.goodShell x.val (I01.modification x.val ξ D).1
      (I01.modification x.val ξ D).2 c) :=
    (hmod.1.2.2.2.1 c).1.inter
      (((hr Ω x.val x.property.1).1.comp measurable_fst) (hmod.2.2.2.2.1 c))
  have hrecipe : Measurable (fun ω => (I01.visitRecipe x.val ξ D η₀ c ω : ℕ)) :=
    (measurable_of_countable _).comp (recipe_measurable x.val ξ D η₀ c)
  exact (hgood.nullMeasurableSet.inter hhole).inter
    (hrecipe (measurableSet_singleton a)).nullMeasurableSet

#print axioms interval_visit_null
#print axioms relaxed_event_of
#print axioms hit_event_of
end CriticalFK.P569
