import CriticalFK.P1917Read
import CriticalFK.P1916
import CriticalFK.P1747Gen

/-! P1917: `event` is Borel up to a null set of places and fields (`event_borel`), so `walledHit` is a mean of `chance` (`hit_eq`). -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1917
open I01 P567 P1874

attribute [local irreducible] movedTest supportCoordinate

theorem wide_measurable (t : ℝ) : Measurable (wideChart t) := by unfold wideChart; fun_prop

theorem event_borel (hC : S02.CLE4SphereLaw) (h9 : S08.P5_9) (h6 : S10.P6_1) (hw : S43.WholePlane) (hm : S43.WholePlaneMobius)
    {Ω : Type} [MeasurableSpace Ω] {x : OrdinaryData Ω} (hx : IsOrdinaryExtraction x) {t : ℝ} (ht : 0 < t) :
    ∃ G : Set (Place × FieldPair), MeasurableSet G ∧ (∀ y : Place, y.2 ≠ 0 → ∀ᵐ F ∂fieldLaw x, (y, F) ∈ G) ∧
      ∀ E : Set NearRead, MeasurableSet E → ∃ A : Set ((Place × FieldPair) × PassageProfiles), MeasurableSet A ∧
        ∀ p ∈ G, ∀ v, (p, v) ∈ event t E ↔ (p, v) ∈ A := by
  have hB := P705.BothColours_of hC h9 h6 (P706.WholeWallExhaustion_of h6 hw hm)
  have hac : (fieldLaw x).map Prod.snd ≪ S10.auxiliaryLaw :=
    ((P1451.ordinary_class hC h6.1 hB hx).1.map measurable_snd).trans Measure.quasiMeasurePreserving_snd.absolutelyContinuous
  obtain ⟨E0, hE0, hJ⟩ := P705.enclosed_borel h6.2.1 (isCompact_closedBall (10:ℂ) (5 * t)) wide
  obtain ⟨N, hN, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 hJ)
  have mz : Measurable fun p : Place × FieldPair => P1916.zoomed (wideChart t p.1, p.2) :=
    P1916.zoomed_measurable.comp (((wide_measurable t).comp measurable_fst).prodMk measurable_snd)
  refine ⟨{p | p.1.2 ≠ 0} ∩ {p | (P1916.zoomed (wideChart t p.1, p.2)).2 ∉ N},
    (measurable_fst.snd (measurableSet_singleton (0:ℂ)).compl).inter (mz.snd hNm.compl), fun y hy => ?_, fun E hE => ?_⟩
  · obtain ⟨m1, m2⟩ := P705.affine_field (wideChart t y).1 (wide_ne ht hy)
    have h1 : ∀ᵐ J ∂S10.auxiliaryLaw, J ∉ N := measure_eq_zero_iff_ae_notMem.1 hN0
    rw [← m2] at h1
    have h2 := ae_of_ae_map measurable_snd.aemeasurable (hac.ae_le (ae_of_ae_map m1.aemeasurable h1))
    filter_upwards [h2] with F hF
    refine ⟨hy, ?_⟩
    change (P1916.zoomed (wideChart t y, F)).2 ∉ N
    rw [← P1916.zoomed_eq (wide_ne ht hy)]
    exact hF
  · have mr : Measurable fun q : (Place × FieldPair) × PassageProfiles =>
        ((S16.localFields near (P1916.zoomed q.1), moveRead q.1.1.1 q.1.1.2 (Metric.closedBall 10 4) q.2) : NearRead) :=
      ((P1916.localFields_measurable near).comp (P1916.zoomed_measurable.comp measurable_fst)).prodMk
        ((P1916.movedPair_measurable (supportCoordinate (Metric.closedBall 10 4))).comp (measurable_fst.fst.prodMk measurable_snd))
    have m3 : MeasurableSet {q : (Place × FieldPair) × PassageProfiles | (P1916.zoomed (wideChart t q.1.1, q.1.2)).2 ∈ E0} :=
      (measurable_snd.comp (mz.comp measurable_fst)) hE0
    refine ⟨{q | ((S16.localFields near (P1916.zoomed q.1), moveRead q.1.1.1 q.1.1.2 (Metric.closedBall 10 4) q.2) : NearRead) ∈ E} ∩
      {q | (P1916.zoomed (wideChart t q.1.1, q.1.2)).2 ∈ E0}, (mr hE).inter m3, fun p hp v => ?_⟩
    have g1 : Good t p.1 p.2 ↔ (P1916.zoomed (wideChart t p.1, p.2)).2 ∈ E0 := by
      unfold Good
      rw [P1916.zoomed_eq (wide_ne ht hp.1)]
      have h3 := not_not.1 fun h => hp.2 (hN h)
      exact h3 _
    change (readAt p.1 p.2 v ∈ E ∧ Good t p.1 p.2) ↔ _
    rw [g1, readAt, P1916.zoomed_eq hp.1]
    rfl

variable {Ω : Type} [MeasurableSpace Ω] {x : OrdinaryData Ω} (ξ : ℝ)

theorem profiles_measurable (hx : IsOrdinaryExtraction x) (i : ℤ) :
    Measurable fun ω : OrdinaryFieldSample Ω => ordinaryProfiles x ξ i ω.1 :=
  (P519.OrdinaryProfilesMeasurable_of Ω x hx ξ i).comp measurable_fst

theorem hit_eq [IsFiniteMeasure (ordinaryFieldLaw x)] (hx : IsOrdinaryExtraction x) {t : ℝ} {G : Set (Place × FieldPair)} (i : ℤ) {E : Set NearRead}
    {A : Set ((Place × FieldPair) × PassageProfiles)} (hA : MeasurableSet A) (h : ∀ p ∈ G, ∀ v, (p, v) ∈ event t E ↔ (p, v) ∈ A)
    {y : Place} (hy : ∀ᵐ F ∂fieldLaw x, (y, F) ∈ G) : walledHit x ξ t i E y = ∫⁻ F, chance x ξ t i E (y, F) ∂fieldLaw x := by
  have hF := P519.fields_measurable x hx
  have hX := profiles_measurable ξ hx i
  have h1 := P1747.prob_section (P := ordinaryFieldLaw x) hF hX (g := fun F : FieldPair => (y, F)) measurable_prodMk_left hA MeasurableSet.univ
  rw [preimage_univ, univ_inter, Measure.restrict_univ] at h1
  have h2 : walledHit x ξ t i E y = ordinaryFieldLaw x {ω | ((y, ordinaryFields x ω), ordinaryProfiles x ξ i ω.1) ∈ A} := by
    refine measure_congr ?_
    filter_upwards [ae_of_ae_map hF.aemeasurable hy] with ω hω
    exact propext (h _ hω _)
  rw [h2, h1]
  refine lintegral_congr_ae ?_
  filter_upwards [hy] with F hF
  exact congrArg _ (Set.ext fun v => (h _ hF v).symm)

theorem chance_aemeasurable [IsFiniteMeasure (ordinaryFieldLaw x)] {t : ℝ} {G : Set (Place × FieldPair)} (hG : ∀ᵐ p ∂spots.prod (fieldLaw x), p ∈ G)
    (i : ℤ) {E : Set NearRead} {A : Set ((Place × FieldPair) × PassageProfiles)} (hA : MeasurableSet A)
    (h : ∀ p ∈ G, ∀ v, (p, v) ∈ event t E ↔ (p, v) ∈ A) : AEMeasurable (chance x ξ t i E) (spots.prod (fieldLaw x)) := by
  refine ⟨fun p => (profileKernel x ξ i).comap (Prod.snd : Place × FieldPair → FieldPair) measurable_snd p {v | (p, v) ∈ A},
    Kernel.measurable_kernel_prodMk_left hA, ?_⟩
  filter_upwards [hG] with p hp
  exact congrArg _ (Set.ext fun v => h p hp v)

end CriticalFK.P1917
#print axioms CriticalFK.P1917.event_borel
