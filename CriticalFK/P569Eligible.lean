import CriticalFK.P1412Graph
import CriticalFK.P569RawVisits
import CriticalFK.P519Fields
import CriticalFK.P519Versions
import CriticalFK.P1437
import CriticalFK.P546Clauses

/-! P569: the eligible outputs of one shell form a completed-measurable set. The choice of the path and of the two
times is a projection of a Borel set. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P569

/-- Time which a path spends in an open set during an interval. -/
theorem occupation_measurable {O : Window} {A : Set O} (hA : IsOpen A) :
    Measurable fun z : C(ℝ, O) × ℝ × ℝ => volume (Icc z.2.1 z.2.2 ∩ z.1 ⁻¹' A) := by
  have hS : MeasurableSet {z : (C(ℝ, O) × ℝ × ℝ) × ℝ | z.2 ∈ Icc z.1.2.1 z.1.2.2 ∧ z.1.1 z.2 ∈ A} := by
    refine ((measurableSet_le measurable_fst.snd.fst measurable_snd).inter
      (measurableSet_le measurable_snd measurable_fst.snd.snd)).inter ?_
    have he : Measurable (fun p : C(ℝ, O) × ℝ => p.1 p.2) := (ContinuousEval.continuous_eval).measurable
    exact (he.comp (measurable_fst.fst.prodMk measurable_snd)) hA.measurableSet
  exact measurable_measure_prodMk_left (ν := (volume : Measure ℝ)) hS

theorem eligible_null {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {O : Window} {W : ℕ → Type} {E : S17.PassageData Ω O W} (hE : S17.MeasurableReader E)
    {d : Ω → P02.Distance O} (hd : Measurable d) (hlen : ∀ᵐ ω ∂μ, P02.IsLocalLengthMetric (d ω))
    {v : S18.Witness O} (hs : v.Safe) {disk : Set O} (hdisk : IsOpen disk) (C δ u B₀ a' : ℝ) :
    NullMeasurableSet {ω | ∃ (L : ℝ) (γ : C(ℝ, O)), S18.ArcGeodesic (d ω) v.W v.p₀ v.p₁ L γ ∧
      range γ ⊆ v.K ∧ ∃ s t : ℝ, S18.GainInterval E ω v.U disk γ L C δ u B₀ a' s t} μ := by
  have : PolishSpace O := O.2.polishSpace
  have : PolishSpace C(ℝ,O) := LQGMetric.polishSpace_continuousMap _ _
  obtain ⟨G, hG, hver⟩ := P1412.Gap5_of Ω O μ inferInstance d v hd hlen hs
  have hL : AEMeasurable (fun ω => (v.length (d ω)).toReal) μ :=
    (internal_aemeasurable μ hd hs.2.1 measurable_const measurable_const).ennreal_toReal
  let l := hL.mk
  let B : Set (Ω × (C(ℝ, O) × ℝ × ℝ)) := {z | (z.1, z.2.1) ∈ G ∧ 0 ≤ z.2.2.1 ∧ z.2.2.1 ≤ z.2.2.2 ∧
    z.2.2.2 ≤ l z.1 ∧ z.2.2.2 - z.2.2.1 ≤ B₀ ∧
    ENNReal.ofReal (a' * u / 2) ≤ volume (Icc z.2.2.1 z.2.2.2 ∩ z.2.1 ⁻¹' disk) ∧
    S17.F_U E z.1 v.U (z.2.1 z.2.2.1) (z.2.1 z.2.2.2) + ENNReal.ofReal (δ * u) ≤
      ENNReal.ofReal (C * (z.2.2.2 - z.2.2.1))}
  have he : Measurable (fun p : C(ℝ, O) × ℝ => p.1 p.2) := (ContinuousEval.continuous_eval).measurable
  have hF : Measurable fun z : Ω × O × O => S17.F_U E z.1 v.U z.2.1 z.2.2 :=
    measurable_of_Iio fun r => P363.measurableSet_F_U_lt hE hs.1 r
  have hB : MeasurableSet B := by
    have m0 : Measurable fun z : Ω × (C(ℝ, O) × ℝ × ℝ) => z.2.2.1 := measurable_snd.snd.fst
    have m1 : Measurable fun z : Ω × (C(ℝ, O) × ℝ × ℝ) => z.2.2.2 := measurable_snd.snd.snd
    have mg : Measurable fun z : Ω × (C(ℝ, O) × ℝ × ℝ) => z.2.1 := measurable_snd.fst
    refine (hG.preimage (measurable_fst.prodMk mg)).inter ((measurableSet_le measurable_const m0).inter
      ((measurableSet_le m0 m1).inter ((measurableSet_le m1 (hL.measurable_mk.comp measurable_fst)).inter
      ((measurableSet_le (m1.sub m0) measurable_const).inter
      ((measurableSet_le measurable_const ((occupation_measurable hdisk).comp measurable_snd)).inter
      (measurableSet_le ((hF.comp (measurable_fst.prodMk
        ((he.comp (mg.prodMk m0)).prodMk (he.comp (mg.prodMk m1))))).add measurable_const)
        ((m1.sub m0).const_mul C).ennreal_ofReal))))))
  refine (P368.null_projection μ hB).congr ?_
  filter_upwards [hver, hL.ae_eq_mk] with ω h1 h2
  refine propext ⟨?_, ?_⟩
  · rintro ⟨⟨_, γ, s, t⟩, ⟨g1, g2, g3, g4, g5, g6, g7⟩, rfl⟩
    obtain ⟨k1, k2⟩ := (h1 γ).1 g1
    exact ⟨_, γ, k1, k2, s, t, g2, g3, by rw [h2]; exact g4, g5, g6, g7⟩
  · rintro ⟨L, γ, k1, k2, s, t, g2, g3, g4, g5, g6, g7⟩
    have hLL : L = (v.length (d ω)).toReal := by
      have : v.length (d ω) = ENNReal.ofReal L := k1.2.2.2.2.2.2.2
      rw [this, ENNReal.toReal_ofReal k1.1]
    subst hLL
    exact ⟨(ω, γ, s, t), ⟨(h1 γ).2 ⟨k1, k2⟩, g2, g3, by rw [h2] at g4; exact g4, g5, g6, g7⟩, rfl⟩

theorem Visits_actual_of (h9 : CriticalFK.I01.E9_9_actual) (hf : CriticalFK.I01.OrdinaryFieldExtension_repaired)
    (hp : CriticalFK.I01.OrdinaryProposalRealization_repaired) (hl : CriticalFK.I01.L9_6_actual) :
    CriticalFK.I01.Visits_actual := by
  intro ξ D hD Ω _ _ x hu h0 h1 hg η₀ hη₀
  have hv := P519.Comparison_versions_of
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := visit_event_of h9 hf hp ξ D hD Ω x hu h0 h1 hg η₀ hη₀
  have hrel := relaxed_event_of h9 hv hf hp ξ D hD Ω x hu h0 h1 hg η₀ hη₀
  refine ⟨a1, a2, a3, a4, a5, hrel,
    hit_event_of h9 hv P519.OrdinaryRetainedMeasurable_of hf hp hl ξ D hD Ω x hu h0 h1 hg η₀ hη₀, fun e c => ?_, a6⟩
  have hmod := hl ξ D hD Ω x hu h0 h1 hg
  have : IsProbabilityMeasure x.val.law := x.property.1.2.1
  have hd : Measurable (x.val.metric ξ D) := (hv ξ D hD Ω x.val x.property.1 x.property.2).1 0
  have hm : MeasurePreserving (fun ω : I01.OrdinaryProposalSample Ω => ω.1.1)
      (I01.ordinaryProposalLaw x.val) x.val.law :=
    ⟨measurable_fst.fst, proposal_original_marginal hf hp x.val x.property.1⟩
  have hal : MeasurableSet {ω : I01.OrdinaryProposalSample Ω |
      I01.ordinaryFields x.val ω.1 ∈ (I01.modification x.val ξ D).2.aligned c} :=
    ((P519.OrdinaryRetainedMeasurable_of Ω x.val x.property.1).1.comp measurable_fst) (hmod.2.2.2.2.1 c)
  have hdisk : IsOpen {z : I01.prototypeChart.1 |
      z.1 ∈ S15.enlargedDisk I01.shellGeometry (I01.actualShell c)} :=
    Metric.isOpen_ball.preimage continuous_subtype_val
  exact (hrel e).inter (hal.nullMeasurableSet.inter
    ((eligible_null x.val.law (P546.reader x.property.1 ξ.val 0) hd
      (P546.length_metric P1437.sphere_area_input x.property.1 hD) a2 hdisk _ _ _ _ _).preimage
        hm.quasiMeasurePreserving))

#print axioms Visits_actual_of
end CriticalFK.P569
